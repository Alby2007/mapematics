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

/-- Dropping a positive prime-power exponent costs at least the inverse prime
cyclotomic factor. -/
lemma psiC_prime_pow_div_le_inv_quad {p a b : ℕ} (hp : p.Prime) (hba : b < a) :
    (psiC (p ^ b) : ℚ) / psiC (p ^ a) ≤
      1 / ((p : ℚ) ^ 2 - p + 1) := by
  rw [psiC_prime_pow_div_eq hp]
  have hp1q : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hLpos : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by nlinarith
  have hdenpos : (0 : ℚ) < (p : ℚ) ^ (2 * a + 1) + 1 := by positivity
  rw [div_le_div_iff₀ hdenpos hLpos]
  have hexp : (p : ℚ) ^ (2 * b + 3) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * b + 1) := by
    rw [show 2 * b + 3 = 2 + (2 * b + 1) by omega, pow_add]
  have hxge : (p : ℚ) ≤ (p : ℚ) ^ (2 * b + 1) := by
    have hmono : (p : ℚ) ^ 1 ≤ (p : ℚ) ^ (2 * b + 1) :=
      pow_le_pow_right₀ hp1q.le (by omega)
    simpa using hmono
  have key : ((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1) ≤
      (p : ℚ) ^ (2 * b + 3) + 1 := by
    have hdiff : (p : ℚ) ^ (2 * b + 3) + 1 -
        (((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1)) =
        ((p : ℚ) - 1) * ((p : ℚ) ^ (2 * b + 1) - p) := by
      rw [hexp]
      ring
    have hnonneg : 0 ≤ ((p : ℚ) - 1) * ((p : ℚ) ^ (2 * b + 1) - p) := by
      have h1 : 0 ≤ (p : ℚ) - 1 := by linarith
      have h2 : 0 ≤ (p : ℚ) ^ (2 * b + 1) - p := by linarith
      exact mul_nonneg h1 h2
    linarith
  have hmono : (p : ℚ) ^ (2 * b + 3) ≤ (p : ℚ) ^ (2 * a + 1) := by
    exact pow_le_pow_right₀ hp1q.le (by omega)
  calc
    ((p : ℚ) ^ (2 * b + 1) + 1) * ((p : ℚ) ^ 2 - p + 1)
        ≤ (p : ℚ) ^ (2 * b + 3) + 1 := key
    _ ≤ (p : ℚ) ^ (2 * a + 1) + 1 := by linarith
    _ = 1 * ((p : ℚ) ^ (2 * a + 1) + 1) := by ring

/-- At the smallest prime itself, an adjacent exponent drop is at most the
configuration ratio `psiC q / psiC q²`. -/
lemma psiC_prime_pow_adjacent_div_le_z {q a : ℕ} (hq : q.Prime) (ha : 2 ≤ a) :
    (psiC (q ^ (a - 1)) : ℚ) / psiC (q ^ a) ≤
      (psiC q : ℚ) / psiC (q ^ 2) := by
  rw [psiC_prime_pow_div_eq hq, psiC_prime_rat hq, psiC_prime_sq_rat hq]
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have hDpos : (0 : ℚ) < (q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
    nlinarith [sq_nonneg ((q:ℚ)^2-q), sq_nonneg ((q:ℚ)-1)]
  have hdenpos : (0 : ℚ) < (q : ℚ) ^ (2 * a + 1) + 1 := by positivity
  rw [div_le_div_iff₀ hdenpos hDpos]
  have hexplow : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
  rw [hexplow]
  have hxge : (q : ℚ) ^ 3 ≤ (q : ℚ) ^ (2 * a - 1) := by
    exact pow_le_pow_right₀ hq1.le (by omega)
  have hhigh : (q : ℚ) ^ (2 * a + 1) = (q : ℚ) ^ 2 * (q : ℚ) ^ (2 * a - 1) := by
    rw [show 2 * a + 1 = 2 + (2 * a - 1) by omega, pow_add]
  have hdiff : ((q : ℚ) ^ 2 - q + 1) * ((q : ℚ) ^ (2 * a + 1) + 1) -
      ((q : ℚ) ^ (2 * a - 1) + 1) *
        ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1) =
      ((q : ℚ) - 1) * ((q : ℚ) ^ (2 * a - 1) - q ^ 3) := by
    rw [hhigh]
    ring
  have hnonneg : 0 ≤ ((q : ℚ) - 1) * ((q : ℚ) ^ (2 * a - 1) - q ^ 3) := by
    have h1 : 0 ≤ (q : ℚ) - 1 := by linarith
    have h2 : 0 ≤ (q : ℚ) ^ (2 * a - 1) - q ^ 3 := by linarith
    exact mul_nonneg h1 h2
  linarith

/-- If the larger exponent is at least `3`, the adjacent drop at `q` is
strictly below the configuration ratio. -/
lemma psiC_prime_pow_adjacent_div_lt_z_of_two_lt {q a : ℕ} (hq : q.Prime)
    (ha : 2 < a) :
    (psiC (q ^ (a - 1)) : ℚ) / psiC (q ^ a) <
      (psiC q : ℚ) / psiC (q ^ 2) := by
  rw [psiC_prime_pow_div_eq hq, psiC_prime_rat hq, psiC_prime_sq_rat hq]
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have hDpos : (0 : ℚ) < (q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
    nlinarith [sq_nonneg ((q:ℚ)^2-q), sq_nonneg ((q:ℚ)-1)]
  have hdenpos : (0 : ℚ) < (q : ℚ) ^ (2 * a + 1) + 1 := by positivity
  rw [div_lt_div_iff₀ hdenpos hDpos]
  have hexplow : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
  rw [hexplow]
  have hxgt : (q : ℚ) ^ 3 < (q : ℚ) ^ (2 * a - 1) := by
    exact pow_lt_pow_right₀ hq1 (by omega)
  have hhigh : (q : ℚ) ^ (2 * a + 1) = (q : ℚ) ^ 2 * (q : ℚ) ^ (2 * a - 1) := by
    rw [show 2 * a + 1 = 2 + (2 * a - 1) by omega, pow_add]
  have hdiff : ((q : ℚ) ^ 2 - q + 1) * ((q : ℚ) ^ (2 * a + 1) + 1) -
      ((q : ℚ) ^ (2 * a - 1) + 1) *
        ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1) =
      ((q : ℚ) - 1) * ((q : ℚ) ^ (2 * a - 1) - q ^ 3) := by
    rw [hhigh]
    ring
  have hpos : 0 < ((q : ℚ) - 1) * ((q : ℚ) ^ (2 * a - 1) - q ^ 3) := by
    have h1 : 0 < (q : ℚ) - 1 := by linarith
    have h2 : 0 < (q : ℚ) ^ (2 * a - 1) - q ^ 3 := by linarith
    exact mul_pos h1 h2
  linarith

/-- Comparison of the `q`-configuration denominator with a prime cyclotomic
factor at a larger odd prime. -/
lemma psiC_sq_lt_prime_mul_quad {q ℓ : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hℓge : q + 2 ≤ ℓ) :
    (psiC (q ^ 2) : ℚ) < (psiC q : ℚ) * ((ℓ : ℚ) ^ 2 - ℓ + 1) := by
  rw [psiC_prime_sq_rat hq, psiC_prime_rat hq]
  have hq3nat : 3 ≤ q := by
    have hq2le : 2 ≤ q := hq.two_le
    omega
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast hq3nat
  have hℓgeQ : ((q + 2 : ℕ) : ℚ) ≤ ℓ := by exact_mod_cast hℓge
  have hℓgeQ' : (q : ℚ) + 2 ≤ ℓ := by norm_num at hℓgeQ ⊢; exact hℓgeQ
  set x : ℚ := (q : ℚ) with hxdef
  set y : ℚ := (ℓ : ℚ) with hydef
  set t : ℚ := y - x - 2 with htdef
  have ht : 0 ≤ t := by
    rw [htdef, hydef, hxdef]
    linarith
  have hyeq : y = x + 2 + t := by
    rw [htdef]
    ring
  have hdiff :
      ((x : ℚ) ^ 2 - x + 1) * ((y : ℚ) ^ 2 - y + 1) -
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) =
        t ^ 2 * x ^ 2 - t ^ 2 * x + t ^ 2 + 2 * t * x ^ 3 +
          t * x ^ 2 - t * x + 3 * t + 3 * x ^ 3 + x + 2 := by
    rw [hyeq]
    ring
  have hpos : 0 < t ^ 2 * x ^ 2 - t ^ 2 * x + t ^ 2 + 2 * t * x ^ 3 +
      t * x ^ 2 - t * x + 3 * t + 3 * x ^ 3 + x + 2 := by
    have hx3 : (3 : ℚ) ≤ x := by rw [hxdef]; exact hq3
    have hxpos : (0 : ℚ) < x := by linarith
    have hxm1 : 0 ≤ x - 1 := by linarith
    have hgroup :
        t ^ 2 * x ^ 2 - t ^ 2 * x + t ^ 2 + 2 * t * x ^ 3 +
          t * x ^ 2 - t * x + 3 * t + 3 * x ^ 3 + x + 2 =
        x * (x - 1) * t ^ 2 + t ^ 2 + 2 * t * x ^ 3 +
          x * (x - 1) * t + 3 * t + 3 * x ^ 3 + x + 2 := by ring
    rw [hgroup]
    positivity
  rw [hxdef, hydef] at hdiff
  linarith

/-- At `q`, the whole exponent drop is bounded by the adjacent `2 → 1`
configuration drop. -/
lemma psiC_sq_mul_self_pow_le_of_exp_lt {q a b : ℕ} (hq : q.Prime)
    (hba : b < a) (ha2 : 2 ≤ a) :
    (psiC (q ^ 2) : ℚ) * psiC (q ^ b) ≤
      (psiC q : ℚ) * psiC (q ^ a) := by
  have hb_le : b ≤ a - 1 := Nat.le_pred_of_lt hba
  have hmonoQ : (psiC (q ^ b) : ℚ) ≤ psiC (q ^ (a - 1)) := by
    exact_mod_cast psiC_prime_pow_mono hq hb_le
  have hQ2nonneg : (0 : ℚ) ≤ psiC (q ^ 2) := by positivity
  have hfirst : (psiC (q ^ 2) : ℚ) * psiC (q ^ b) ≤
      (psiC (q ^ 2) : ℚ) * psiC (q ^ (a - 1)) :=
    mul_le_mul_of_nonneg_left hmonoQ hQ2nonneg
  have hadj := psiC_prime_pow_adjacent_div_le_z hq ha2
  have hdena : (0 : ℚ) < psiC (q ^ a) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos a).ne'
  have hden2 : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  have hcross : (psiC (q ^ (a - 1)) : ℚ) * psiC (q ^ 2) ≤
      (psiC q : ℚ) * psiC (q ^ a) := by
    have h := (div_le_div_iff₀ hdena hden2).mp hadj
    simpa [mul_comm] using h
  exact hfirst.trans (by simpa [mul_comm] using hcross)

/-- At a larger odd prime, the local drop is strictly smaller than the
`q`-configuration ratio. -/
lemma psiC_sq_mul_prime_pow_lt_of_exp_lt_of_gap {q ℓ a b : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hℓ : ℓ.Prime)
    (hℓge : q + 2 ≤ ℓ) (hba : b < a) :
    (psiC (q ^ 2) : ℚ) * psiC (ℓ ^ b) <
      (psiC q : ℚ) * psiC (ℓ ^ a) := by
  have hdrop := psiC_prime_pow_div_le_inv_quad hℓ hba
  have hdena : (0 : ℚ) < psiC (ℓ ^ a) := by
    exact_mod_cast psiC_pos (pow_pos hℓ.pos a).ne'
  have hLpos : (0 : ℚ) < (ℓ : ℚ) ^ 2 - ℓ + 1 := by
    have hℓ1 : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.one_lt
    nlinarith
  have hdropcross : (psiC (ℓ ^ b) : ℚ) * ((ℓ : ℚ) ^ 2 - ℓ + 1) ≤
      psiC (ℓ ^ a) := by
    have h := (div_le_div_iff₀ hdena hLpos).mp hdrop
    simpa using h
  have hcompare := psiC_sq_lt_prime_mul_quad hq hqodd hℓge
  have hfbpos : (0 : ℚ) < psiC (ℓ ^ b) := by
    exact_mod_cast psiC_pos (pow_pos hℓ.pos b).ne'
  have hstrict1 : (psiC (q ^ 2) : ℚ) * psiC (ℓ ^ b) <
      ((psiC q : ℚ) * ((ℓ : ℚ) ^ 2 - ℓ + 1)) * psiC (ℓ ^ b) :=
    mul_lt_mul_of_pos_right hcompare hfbpos
  have hQ1nonneg : (0 : ℚ) ≤ psiC q := by positivity
  have hsecond : ((psiC q : ℚ) * ((ℓ : ℚ) ^ 2 - ℓ + 1)) * psiC (ℓ ^ b) ≤
      (psiC q : ℚ) * psiC (ℓ ^ a) := by
    calc
      ((psiC q : ℚ) * ((ℓ : ℚ) ^ 2 - ℓ + 1)) * psiC (ℓ ^ b)
          = (psiC q : ℚ) * ((psiC (ℓ ^ b) : ℚ) * ((ℓ : ℚ) ^ 2 - ℓ + 1)) := by ring
      _ ≤ (psiC q : ℚ) * psiC (ℓ ^ a) :=
        mul_le_mul_of_nonneg_left hdropcross hQ1nonneg
  exact hstrict1.trans_le hsecond

/-- Odd primes in the smallest-prime situation are either equal or at least
two apart. -/
lemma odd_prime_gap_two {q ℓ : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2) (hqle : q ≤ ℓ) (hne : ℓ ≠ q) :
    q + 2 ≤ ℓ := by
  have hlt : q < ℓ := lt_of_le_of_ne hqle hne.symm
  have hqo : Odd q := hq.odd_of_ne_two hqodd
  have hlo : Odd ℓ := hℓ.odd_of_ne_two hℓodd
  obtain ⟨a, ha⟩ := hqo
  obtain ⟨b, hb⟩ := hlo
  omega

/-- The uniform local factor estimate behind the general `z`-bound. -/
lemma psiC_sq_mul_prime_pow_le_of_exp_lt {q ℓ a b : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2)
    (hqle : q ≤ ℓ) (hba : b < a) (hqcond : ℓ = q → 2 ≤ a) :
    (psiC (q ^ 2) : ℚ) * psiC (ℓ ^ b) ≤
      (psiC q : ℚ) * psiC (ℓ ^ a) := by
  by_cases hℓq : ℓ = q
  · subst ℓ
    exact psiC_sq_mul_self_pow_le_of_exp_lt hq hba (hqcond rfl)
  · have hgap : q + 2 ≤ ℓ := odd_prime_gap_two hq hqodd hℓ hℓodd hqle hℓq
    exact (psiC_sq_mul_prime_pow_lt_of_exp_lt_of_gap hq hqodd hℓ hgap hba).le

/-- `psiC` on prime powers is strictly increasing in the exponent. -/
lemma psiC_prime_pow_strictMono_sg {p a b : ℕ} (hp : p.Prime) (hab : b < a) :
    psiC (p ^ b) < psiC (p ^ a) := by
  have key : (p + 1) * psiC (p ^ b) < (p + 1) * psiC (p ^ a) := by
    rw [psiC_prime_pow hp, psiC_prime_pow hp]
    exact Nat.add_lt_add_right
      (Nat.pow_lt_pow_right hp.one_lt (show 2 * b + 1 < 2 * a + 1 by omega)) 1
  exact (Nat.mul_lt_mul_left (Nat.succ_pos p)).mp key

/-- Adjacent form of the local estimate at `q`. -/
lemma psiC_sq_mul_self_pow_pred_le {q a : ℕ} (hq : q.Prime) (ha2 : 2 ≤ a) :
    (psiC (q ^ 2) : ℚ) * psiC (q ^ (a - 1)) ≤
      (psiC q : ℚ) * psiC (q ^ a) := by
  have hadj := psiC_prime_pow_adjacent_div_le_z hq ha2
  have hdena : (0 : ℚ) < psiC (q ^ a) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos a).ne'
  have hden2 : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  have hcross : (psiC (q ^ (a - 1)) : ℚ) * psiC (q ^ 2) ≤
      (psiC q : ℚ) * psiC (q ^ a) :=
    (div_le_div_iff₀ hdena hden2).mp hadj
  simpa [mul_comm] using hcross

/-- Tightness of the uniform local factor estimate: equality occurs only for
the adjacent `2 → 1` drop at the smallest prime itself. -/
lemma psiC_sq_mul_prime_pow_eq_tight {q ℓ a b : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hℓ : ℓ.Prime) (hℓodd : ℓ ≠ 2)
    (hqle : q ≤ ℓ) (hba : b < a) (hqcond : ℓ = q → 2 ≤ a)
    (heq : (psiC (q ^ 2) : ℚ) * psiC (ℓ ^ b) =
      (psiC q : ℚ) * psiC (ℓ ^ a)) :
    ℓ = q ∧ a = 2 ∧ b = 1 := by
  by_cases hℓq : ℓ = q
  · subst ℓ
    have ha2 : 2 ≤ a := hqcond rfl
    have hb_le : b ≤ a - 1 := Nat.le_pred_of_lt hba
    have hb_eq : b = a - 1 := by
      by_contra hne
      have hblt : b < a - 1 := lt_of_le_of_ne hb_le hne
      have hstrictnat : psiC (q ^ b) < psiC (q ^ (a - 1)) :=
        psiC_prime_pow_strictMono_sg hq hblt
      have hstrictQ : (psiC (q ^ b) : ℚ) < psiC (q ^ (a - 1)) := by
        exact_mod_cast hstrictnat
      have hQ2pos : (0 : ℚ) < psiC (q ^ 2) := by
        exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
      have hfirst : (psiC (q ^ 2) : ℚ) * psiC (q ^ b) <
          (psiC (q ^ 2) : ℚ) * psiC (q ^ (a - 1)) :=
        mul_lt_mul_of_pos_left hstrictQ hQ2pos
      have hsecond := psiC_sq_mul_self_pow_pred_le hq ha2
      linarith
    have ha_eq : a = 2 := by
      by_contra hne
      have ha2lt : 2 < a := by omega
      have hadjstrict := psiC_prime_pow_adjacent_div_lt_z_of_two_lt hq ha2lt
      have hdena : (0 : ℚ) < psiC (q ^ a) := by
        exact_mod_cast psiC_pos (pow_pos hq.pos a).ne'
      have hden2 : (0 : ℚ) < psiC (q ^ 2) := by
        exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
      have hcrossstrict : (psiC (q ^ (a - 1)) : ℚ) * psiC (q ^ 2) <
          (psiC q : ℚ) * psiC (q ^ a) :=
        (div_lt_div_iff₀ hdena hden2).mp hadjstrict
      have hmonoQ : (psiC (q ^ b) : ℚ) ≤ psiC (q ^ (a - 1)) := by
        rw [hb_eq]
      have hQ2nonneg : (0 : ℚ) ≤ psiC (q ^ 2) := by positivity
      have hfirst : (psiC (q ^ 2) : ℚ) * psiC (q ^ b) ≤
          (psiC (q ^ 2) : ℚ) * psiC (q ^ (a - 1)) :=
        mul_le_mul_of_nonneg_left hmonoQ hQ2nonneg
      have hsecond : (psiC (q ^ 2) : ℚ) * psiC (q ^ (a - 1)) <
          (psiC q : ℚ) * psiC (q ^ a) := by
        simpa [mul_comm] using hcrossstrict
      linarith
    exact ⟨rfl, ha_eq, by omega⟩
  · have hgap : q + 2 ≤ ℓ := odd_prime_gap_two hq hqodd hℓ hℓodd hqle hℓq
    have hstrict := psiC_sq_mul_prime_pow_lt_of_exp_lt_of_gap hq hqodd hℓ hgap hba
    linarith

/-- Cross-multiplied form of the general cyclic-divisor drop bound. -/
theorem sg_z_bound_cross {q s d : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2)
    (hsodd : Odd s) (hmin : s.minFac = q) (hq2s : q ^ 2 ∣ s)
    (hdvd : d ∣ s) (hdne : d ≠ s) :
    (psiC (q ^ 2) : ℚ) * psiC d ≤ (psiC q : ℚ) * psiC s := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hd0 : d ≠ 0 := by
    intro hdzero
    subst d
    exact hs0 (Nat.eq_zero_of_zero_dvd hdvd)
  have hfacle : d.factorization ≤ s.factorization :=
    (Nat.factorization_le_iff_dvd hd0 hs0).mpr hdvd
  have hsupp : d.primeFactors ⊆ s.primeFactors := by
    rw [← Nat.support_factorization d, ← Nat.support_factorization s]
    exact Finsupp.support_mono hfacle
  have hpsi_d_ext_nat : psiC d = ∏ p ∈ s.primeFactors, psiC (p ^ d.factorization p) := by
    calc
      psiC d = ∏ p ∈ d.primeFactors, psiC (p ^ d.factorization p) :=
        psiC_eq_prod_primeFactors hd0
      _ = ∏ p ∈ s.primeFactors, psiC (p ^ d.factorization p) := by
        refine Finset.prod_subset hsupp ?_
        intro p hp_s hp_not_d
        have hzero : d.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp_not_d
        rw [hzero, pow_zero]
        exact psiC_one
  have hpsi_s_nat : psiC s = ∏ p ∈ s.primeFactors, psiC (p ^ s.factorization p) :=
    psiC_eq_prod_primeFactors hs0
  have hstrict_exists : ∃ p ∈ s.primeFactors, d.factorization p < s.factorization p := by
    by_contra hno
    have hall : ∀ p, d.factorization p = s.factorization p := by
      intro p
      by_cases hp : p ∈ s.primeFactors
      · have hnotlt : ¬ d.factorization p < s.factorization p := by
          intro hlt
          exact hno ⟨p, hp, hlt⟩
        exact le_antisymm (hfacle p) (Nat.le_of_not_lt hnotlt)
      · have hszero : s.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        have hle : d.factorization p ≤ 0 := hszero ▸ hfacle p
        have hdzero : d.factorization p = 0 := Nat.eq_zero_of_le_zero hle
        rw [hdzero, hszero]
    have hfeq : d.factorization = s.factorization := Finsupp.ext hall
    have hds : d = s := Nat.factorization_inj (by simp [hd0]) (by simp [hs0]) hfeq
    exact hdne hds
  obtain ⟨ℓ, hℓs, hlt⟩ := hstrict_exists
  let fa : ℚ := psiC (ℓ ^ s.factorization ℓ)
  let fb : ℚ := psiC (ℓ ^ d.factorization ℓ)
  let Ra : ℚ := ∏ p ∈ s.primeFactors.erase ℓ, (psiC (p ^ s.factorization p) : ℚ)
  let Rb : ℚ := ∏ p ∈ s.primeFactors.erase ℓ, (psiC (p ^ d.factorization p) : ℚ)
  have hℓprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓs
  have hℓne2 : ℓ ≠ 2 := by
    intro hℓ2
    subst ℓ
    have h2dvd : 2 ∣ s := Nat.dvd_of_mem_primeFactors hℓs
    rcases h2dvd with ⟨m, hm⟩
    rcases hsodd with ⟨k, hk⟩
    omega
  have hℓdvd_s : ℓ ∣ s := Nat.dvd_of_mem_primeFactors hℓs
  have hqleℓ : q ≤ ℓ := by
    have hm := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd_s
    rwa [hmin] at hm
  have hqcond : ℓ = q → 2 ≤ s.factorization ℓ := by
    intro hℓq
    subst ℓ
    have hq2le : Nat.factorization (q ^ 2) ≤ s.factorization :=
      (Nat.factorization_le_iff_dvd (pow_pos hqprime.pos 2).ne' hs0).mpr hq2s
    have hq2fact : Nat.factorization (q ^ 2) q = 2 := by
      rw [Nat.Prime.factorization_pow hqprime]
      simp
    have := hq2le q
    omega
  have hstrict : (psiC (q ^ 2) : ℚ) * fb ≤ (psiC q : ℚ) * fa := by
    dsimp [fa, fb]
    exact psiC_sq_mul_prime_pow_le_of_exp_lt hqprime hqodd hℓprime hℓne2 hqleℓ hlt hqcond
  have hres : Rb ≤ Ra := by
    dsimp [Ra, Rb]
    refine Finset.prod_le_prod₀ (fun p hp => by positivity) ?_
    intro p hp
    have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
    exact_mod_cast psiC_prime_pow_mono (Nat.prime_of_mem_primeFactors hps) (hfacle p)
  have hRbn : 0 ≤ Rb := by
    dsimp [Rb]
    positivity
  have hRan : 0 ≤ Ra := by
    dsimp [Ra]
    positivity
  have hfbn : 0 ≤ fb := by
    dsimp [fb]
    positivity
  have hprod_compare : (psiC (q ^ 2) : ℚ) * (fb * Rb) ≤
      (psiC q : ℚ) * (fa * Ra) := by
    calc
      (psiC (q ^ 2) : ℚ) * (fb * Rb) ≤ (psiC (q ^ 2) : ℚ) * (fb * Ra) := by
        have hresfb : fb * Rb ≤ fb * Ra :=
          mul_le_mul_of_nonneg_left hres hfbn
        exact mul_le_mul_of_nonneg_left hresfb (by positivity)
      _ = ((psiC (q ^ 2) : ℚ) * fb) * Ra := by ring
      _ ≤ ((psiC q : ℚ) * fa) * Ra :=
        mul_le_mul_of_nonneg_right hstrict hRan
      _ = (psiC q : ℚ) * (fa * Ra) := by ring
  have hd_factor : (psiC d : ℚ) = fb * Rb := by
    have hdext : (psiC d : ℚ) =
        ∏ p ∈ s.primeFactors, (psiC (p ^ d.factorization p) : ℚ) := by
      exact_mod_cast hpsi_d_ext_nat
    rw [hdext]
    dsimp [fb, Rb]
    exact (Finset.mul_prod_erase s.primeFactors
      (fun p => (psiC (p ^ d.factorization p) : ℚ)) hℓs).symm
  have hs_factor : (psiC s : ℚ) = fa * Ra := by
    have hsext : (psiC s : ℚ) =
        ∏ p ∈ s.primeFactors, (psiC (p ^ s.factorization p) : ℚ) := by
      exact_mod_cast hpsi_s_nat
    rw [hsext]
    dsimp [fa, Ra]
    exact (Finset.mul_prod_erase s.primeFactors
      (fun p => (psiC (p ^ s.factorization p) : ℚ)) hℓs).symm
  rw [hd_factor, hs_factor]
  exact hprod_compare

/-- General `z`-bound for every odd prime `q`. -/
theorem sg_z_bound {q s d : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2)
    (hsodd : Odd s) (hmin : s.minFac = q) (hq2s : q ^ 2 ∣ s)
    (hdvd : d ∣ s) (hdne : d ≠ s) :
    (psiC d : ℚ) / psiC s ≤ (psiC q : ℚ) / psiC (q ^ 2) := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hpsiSpos : (0 : ℚ) < psiC s := by
    exact_mod_cast psiC_pos hs0
  have hpsiQ2pos : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hqprime.pos 2).ne'
  rw [div_le_div_iff₀ hpsiSpos hpsiQ2pos]
  have hcross := sg_z_bound_cross hqprime hqodd hsodd hmin hq2s hdvd hdne
  simpa [mul_comm] using hcross

/-- Equality case of `sg_z_bound`: the cyclic-divisor drop attains the
configuration ratio only when the `q`-part of `s` is exactly `q²` and the
proper divisor is exactly division by one factor of `q`. -/
theorem sg_z_bound_eq {q s d : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2)
    (hsodd : Odd s) (hmin : s.minFac = q) (hq2s : q ^ 2 ∣ s)
    (hdvd : d ∣ s) (hdne : d ≠ s)
    (heq : (psiC d : ℚ) / psiC s = (psiC q : ℚ) / psiC (q ^ 2)) :
    s.factorization q = 2 ∧ d * q = s := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hd0 : d ≠ 0 := by
    intro hdzero
    subst d
    exact hs0 (Nat.eq_zero_of_zero_dvd hdvd)
  -- cross-multiplied equality
  have hpsi_pos : (0 : ℚ) < psiC s := by exact_mod_cast psiC_pos hs0
  have hpsiQ2pos : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hqprime.pos 2).ne'
  have hcross : (psiC (q ^ 2) : ℚ) * psiC d = (psiC q : ℚ) * psiC s := by
    rw [div_eq_div_iff hpsi_pos.ne' hpsiQ2pos.ne'] at heq
    linarith
  -- factorization comparison machinery (as in z_bound_cross)
  have hfacle : d.factorization ≤ s.factorization :=
    (Nat.factorization_le_iff_dvd hd0 hs0).mpr hdvd
  have hsupp : d.primeFactors ⊆ s.primeFactors := by
    rw [← Nat.support_factorization d, ← Nat.support_factorization s]
    exact Finsupp.support_mono hfacle
  have hpsi_d_ext_nat : psiC d = ∏ p ∈ s.primeFactors, psiC (p ^ d.factorization p) := by
    calc
      psiC d = ∏ p ∈ d.primeFactors, psiC (p ^ d.factorization p) :=
        psiC_eq_prod_primeFactors hd0
      _ = ∏ p ∈ s.primeFactors, psiC (p ^ d.factorization p) := by
        refine Finset.prod_subset hsupp ?_
        intro p hp_s hp_not_d
        have hzero : d.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp_not_d
        rw [hzero, pow_zero]
        exact psiC_one
  have hpsi_s_nat : psiC s = ∏ p ∈ s.primeFactors, psiC (p ^ s.factorization p) :=
    psiC_eq_prod_primeFactors hs0
  have hstrict_exists : ∃ p ∈ s.primeFactors, d.factorization p < s.factorization p := by
    by_contra hno
    have hall : ∀ p, d.factorization p = s.factorization p := by
      intro p
      by_cases hp : p ∈ s.primeFactors
      · have hnotlt : ¬ d.factorization p < s.factorization p := by
          intro hlt
          exact hno ⟨p, hp, hlt⟩
        exact le_antisymm (hfacle p) (Nat.le_of_not_lt hnotlt)
      · have hszero : s.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        have hle : d.factorization p ≤ 0 := hszero ▸ hfacle p
        have hdzero : d.factorization p = 0 := Nat.eq_zero_of_le_zero hle
        rw [hdzero, hszero]
    have hfeq : d.factorization = s.factorization := Finsupp.ext hall
    have hds : d = s := Nat.factorization_inj (by simp [hd0]) (by simp [hs0]) hfeq
    exact hdne hds
  obtain ⟨ℓ, hℓs, hlt⟩ := hstrict_exists
  let fa : ℚ := psiC (ℓ ^ s.factorization ℓ)
  let fb : ℚ := psiC (ℓ ^ d.factorization ℓ)
  let Ra : ℚ := ∏ p ∈ s.primeFactors.erase ℓ, (psiC (p ^ s.factorization p) : ℚ)
  let Rb : ℚ := ∏ p ∈ s.primeFactors.erase ℓ, (psiC (p ^ d.factorization p) : ℚ)
  have hℓprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓs
  have hℓne2 : ℓ ≠ 2 := by
    intro hℓ2
    subst ℓ
    have h2dvd : 2 ∣ s := Nat.dvd_of_mem_primeFactors hℓs
    rcases h2dvd with ⟨m, hm⟩
    rcases hsodd with ⟨k, hk⟩
    omega
  have hℓdvd_s : ℓ ∣ s := Nat.dvd_of_mem_primeFactors hℓs
  have hqleℓ : q ≤ ℓ := by
    have hm := Nat.minFac_le_of_dvd hℓprime.two_le hℓdvd_s
    rwa [hmin] at hm
  have hqcond : ℓ = q → 2 ≤ s.factorization ℓ := by
    intro hℓq
    subst ℓ
    have hq2le : Nat.factorization (q ^ 2) ≤ s.factorization :=
      (Nat.factorization_le_iff_dvd (pow_pos hqprime.pos 2).ne' hs0).mpr hq2s
    have hq2fact : Nat.factorization (q ^ 2) q = 2 := by
      rw [Nat.Prime.factorization_pow hqprime]
      simp
    have := hq2le q
    omega
  have hstrict : (psiC (q ^ 2) : ℚ) * fb ≤ (psiC q : ℚ) * fa := by
    dsimp [fa, fb]
    exact psiC_sq_mul_prime_pow_le_of_exp_lt hqprime hqodd hℓprime hℓne2 hqleℓ hlt hqcond
  have hres : Rb ≤ Ra := by
    dsimp [Ra, Rb]
    refine Finset.prod_le_prod₀ (fun p hp => by positivity) ?_
    intro p hp
    have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
    exact_mod_cast psiC_prime_pow_mono (Nat.prime_of_mem_primeFactors hps) (hfacle p)
  have hRbn : 0 ≤ Rb := by
    dsimp [Rb]
    positivity
  have hRan : 0 ≤ Ra := by
    dsimp [Ra]
    positivity
  have hfbn : 0 ≤ fb := by
    dsimp [fb]
    positivity
  have hfbpos : 0 < fb := by
    dsimp [fb]
    exact_mod_cast psiC_pos (pow_pos hℓprime.pos _).ne' 
  have hRapos : 0 < Ra := by
    dsimp [Ra]
    apply Finset.prod_pos
    intro p hp
    have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
    exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne' 
  have hd_factor : (psiC d : ℚ) = fb * Rb := by
    have hdext : (psiC d : ℚ) =
        ∏ p ∈ s.primeFactors, (psiC (p ^ d.factorization p) : ℚ) := by
      exact_mod_cast hpsi_d_ext_nat
    rw [hdext]
    dsimp [fb, Rb]
    exact (Finset.mul_prod_erase s.primeFactors
      (fun p => (psiC (p ^ d.factorization p) : ℚ)) hℓs).symm
  have hs_factor : (psiC s : ℚ) = fa * Ra := by
    have hsext : (psiC s : ℚ) =
        ∏ p ∈ s.primeFactors, (psiC (p ^ s.factorization p) : ℚ) := by
      exact_mod_cast hpsi_s_nat
    rw [hsext]
    dsimp [fa, Ra]
    exact (Finset.mul_prod_erase s.primeFactors
      (fun p => (psiC (p ^ s.factorization p) : ℚ)) hℓs).symm
  -- equality tracking through the chain
  have hchain1 : (psiC (q ^ 2) : ℚ) * (fb * Rb) ≤ (psiC (q ^ 2) : ℚ) * (fb * Ra) := by
    have hresfb : fb * Rb ≤ fb * Ra :=
      mul_le_mul_of_nonneg_left hres hfbn
    exact mul_le_mul_of_nonneg_left hresfb (by positivity)
  have hchain2 : (psiC (q ^ 2) : ℚ) * (fb * Ra) ≤ (psiC q : ℚ) * (fa * Ra) := by
    calc
      (psiC (q ^ 2) : ℚ) * (fb * Ra) = ((psiC (q ^ 2) : ℚ) * fb) * Ra := by ring
      _ ≤ ((psiC q : ℚ) * fa) * Ra := mul_le_mul_of_nonneg_right hstrict hRan
      _ = (psiC q : ℚ) * (fa * Ra) := by ring
  have hendpoints : (psiC (q ^ 2) : ℚ) * (fb * Rb) = (psiC q : ℚ) * (fa * Ra) := by
    rw [← hd_factor, ← hs_factor]
    exact hcross
  have heq1 : fb * Rb = fb * Ra := by
    have hcomb : (psiC (q ^ 2) : ℚ) * (fb * Rb) = (psiC (q ^ 2) : ℚ) * (fb * Ra) := by
      have h1 : (psiC (q ^ 2) : ℚ) * (fb * Ra) ≤ (psiC (q ^ 2) : ℚ) * (fb * Rb) := by
        calc
          (psiC (q ^ 2) : ℚ) * (fb * Ra) ≤ (psiC q : ℚ) * (fa * Ra) := hchain2
          _ = (psiC (q ^ 2) : ℚ) * (fb * Rb) := hendpoints.symm
      exact le_antisymm hchain1 h1
    exact mul_left_cancel₀ hpsiQ2pos.ne' hcomb
  have heq2 : (psiC (q ^ 2) : ℚ) * fb = (psiC q : ℚ) * fa := by
    have heqR : (psiC (q ^ 2) : ℚ) * (fb * Ra) = (psiC q : ℚ) * (fa * Ra) := by
      have h1 : (psiC q : ℚ) * (fa * Ra) ≤ (psiC (q ^ 2) : ℚ) * (fb * Ra) := by
        calc
          (psiC q : ℚ) * (fa * Ra) = (psiC (q ^ 2) : ℚ) * (fb * Rb) := hendpoints.symm
          _ ≤ (psiC (q ^ 2) : ℚ) * (fb * Ra) := hchain1
      exact le_antisymm hchain2 h1
    have hfactored : ((psiC (q ^ 2) : ℚ) * fb) * Ra = ((psiC q : ℚ) * fa) * Ra := by
      calc
        ((psiC (q ^ 2) : ℚ) * fb) * Ra = (psiC (q ^ 2) : ℚ) * (fb * Ra) := by ring
        _ = (psiC q : ℚ) * (fa * Ra) := heqR
        _ = ((psiC q : ℚ) * fa) * Ra := by ring
    exact mul_right_cancel₀ hRapos.ne' hfactored
  have hRbRa : Rb = Ra := mul_left_cancel₀ hfbpos.ne' heq1
  -- the strict prime-power factor is tight: ℓ = 3 with exponents 2 and 1
  have htight := psiC_sq_mul_prime_pow_eq_tight hqprime hqodd hℓprime hℓne2 hqleℓ hlt hqcond heq2
  obtain ⟨hℓq, hsa2, hdb1⟩ := htight
  subst ℓ
  -- termwise equality of the remaining factors
  have hterm : ∀ p ∈ s.primeFactors.erase q,
      (psiC (p ^ d.factorization p) : ℚ) = psiC (p ^ s.factorization p) := by
    apply termwise_eq_of_prod_eq (s := s.primeFactors.erase q)
    · intro p hp
      have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
      exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
    · intro p hp
      have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
      exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
    · intro p hp
      have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
      exact_mod_cast psiC_prime_pow_mono (Nat.prime_of_mem_primeFactors hps) (hfacle p)
    · exact hRbRa
  -- exponent equality away from q
  have hexp_eq : ∀ p, p ≠ q → d.factorization p = s.factorization p := by
    intro p hpneq
    by_cases hps : p ∈ s.primeFactors
    · have hperase : p ∈ s.primeFactors.erase q := Finset.mem_erase.mpr ⟨hpneq, hps⟩
      have hpp := hterm p hperase
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
      by_contra hne
      have hlt' : d.factorization p < s.factorization p :=
        lt_of_le_of_ne (hfacle p) hne
      have hstrictlt : psiC (p ^ d.factorization p) < psiC (p ^ s.factorization p) :=
        psiC_prime_pow_strictMono_sg hpprime hlt'
      have hstrictQ : (psiC (p ^ d.factorization p) : ℚ) <
          psiC (p ^ s.factorization p) := by exact_mod_cast hstrictlt
      exact (ne_of_lt hstrictQ) hpp
    · have hszero : s.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hps
      have hle : d.factorization p ≤ 0 := hszero ▸ hfacle p
      have hdzero : d.factorization p = 0 := Nat.eq_zero_of_le_zero hle
      rw [hdzero, hszero]
  -- assemble: d * q = s by factorization comparison
  have hdsa : d * q = s := by
    apply Nat.factorization_inj (mul_ne_zero hd0 hqprime.ne_zero) hs0
    apply Finsupp.ext
    intro p
    have hdm : (d * q).factorization p = d.factorization p + q.factorization p := by
      rw [Nat.factorization_mul hd0 hqprime.ne_zero]
      rfl
    rw [hdm]
    by_cases hpq : p = q
    · subst p
      have hqfact : q.factorization q = 1 := Nat.Prime.factorization_self hqprime
      rw [hqfact, hdb1, hsa2]
    · have hqfact : q.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization,
          Nat.Prime.primeFactors hqprime]
        simp [Finset.mem_singleton, hpq]
      rw [hqfact, add_zero]
      exact hexp_eq p hpq
  exact ⟨hsa2, hdsa⟩




lemma sg_zmax_lt_one {q : ℕ} (hq : q.Prime) :
    (psiC q : ℚ) / psiC (q ^ 2) < 1 := by
  have hstrictnat : psiC q < psiC (q ^ 2) := by
    simpa using psiC_prime_pow_strictMono_sg hq (show 1 < 2 by norm_num)
  have hstrict : (psiC q : ℚ) < psiC (q ^ 2) := by exact_mod_cast hstrictnat
  have hpos : (0 : ℚ) < psiC (q ^ 2) := by
    exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  exact (div_lt_one hpos).mpr hstrict

lemma sg_u_prime_one_pos {p : ℕ} (hp : p.Prime) :
    0 < u p 1 := by
  rw [u_prime_one_eq hp]
  have hnum : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hden : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by nlinarith
  exact div_pos hnum hden

lemma sg_u_prime_one_lt_one {p : ℕ} (hp : p.Prime) :
    u p 1 < 1 := by
  rw [u_prime_one_eq hp]
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hden : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by nlinarith
  rw [div_lt_one hden]
  nlinarith [sq_nonneg ((p : ℚ) - 1)]

lemma sgBound_pos {q : ℕ} (hq : q.Prime) (hp : (2 * q + 1).Prime) :
    0 < sgBound q := by
  rw [sgBound, qConfigValue]
  have hu0 : 0 < u (2 * q + 1) 1 := sg_u_prime_one_pos hp
  have hu1 : u (2 * q + 1) 1 < 1 := sg_u_prime_one_lt_one hp
  have hz0 : 0 ≤ (psiC q : ℚ) / psiC (q ^ 2) := by
    have hnum : (0 : ℚ) ≤ psiC q := by positivity
    have hden : (0 : ℚ) < psiC (q ^ 2) := by
      exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
    exact div_nonneg hnum hden.le
  have hcorner : 0 ≤ (1 - u (2 * q + 1) 1) * ((psiC q : ℚ) / psiC (q ^ 2)) := by
    have hco : 0 ≤ 1 - u (2 * q + 1) 1 := by linarith
    exact mul_nonneg hco hz0
  linarith

lemma linear_combination_le_corner {u z um zm : ℚ}
    (hu : u ≤ um) (hu1 : u ≤ 1) (hz : z ≤ zm) (hzm1 : zm ≤ 1) :
    (1 - u) * z + u ≤ (1 - um) * zm + um := by
  have h1 : 0 ≤ (1 - u) * (zm - z) :=
    mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hz)
  have h2 : 0 ≤ (um - u) * (1 - zm) :=
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hzm1)
  have hdiff : ((1 - um) * zm + um) - ((1 - u) * z + u) =
      (1 - u) * (zm - z) + (um - u) * (1 - zm) := by ring
  linarith

/-- Step 4b uniformly in the Sophie Germain prime. -/
theorem sg_step4b {q : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hp : (2 * q + 1).Prime)
    (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : q < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = q) (hq2s : q ^ 2 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : q ≤ ℓ) (_hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ sgBound q := by
  have hexp : ∃ ℓ₀ : ℕ, ℓ₀.Prime ∧ q ≤ ℓ₀ ∧ ℓ₀ ∣ r - 1 :=
    ⟨ℓ, hℓprime, hqℓ, hℓpred⟩
  have hu : u r a ≤ u (2 * q + 1) 1 :=
    sg_u_bound hqprime hqodd hp hrprime hqr hexp ha
  have hz : (psiC d : ℚ) / psiC s ≤ (psiC q : ℚ) / psiC (q ^ 2) :=
    sg_z_bound hqprime hqodd hsodd hsmin hq2s hds hdne
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  have hzm1 : (psiC q : ℚ) / psiC (q ^ 2) ≤ 1 :=
    (sg_zmax_lt_one hqprime).le
  rw [sgBound, qConfigValue]
  exact linear_combination_le_corner hu hu1 hz hzm1

/-- The Sophie Germain numerical bundle for the v2 parametric bound. -/
theorem sg_hypotheses {q : ℕ} (hqprime : q.Prime) (hqodd : q ≠ 2)
    (hp : (2 * q + 1).Prime) : Q2HypothesesV2 q (sgBound q) where
  q_prime := hqprime
  q_odd := hqodd
  c_pos := sgBound_pos hqprime hp
  step1 := fun r hrprime hqr => sg_step1 (r := r) hqprime hqodd hp hrprime hqr
  case3 := fun r hrprime hqr hexp => sg_case3 (r := r) hqprime hqodd hp hrprime hqr hexp
  step4b := fun r a s d ℓ hrprime hqr ha hsodd hsmin hq2s hds hdne
    hℓprime hqℓ hℓquot hℓpred =>
      sg_step4b hqprime hqodd hp r a s d ℓ hrprime hqr ha hsodd hsmin hq2s
        hds hdne hℓprime hqℓ hℓquot hℓpred

/-- The Sophie Germain numerical equality bundle at `p = 2q + 1`. -/
theorem sg_equality_hypotheses {q : ℕ} (hqprime : q.Prime) (hqodd : q ≠ 2)
    (hp : (2 * q + 1).Prime) :
    Q2EqualityHypothesesV2 q (2 * q + 1) (sgBound q) where
  base := sg_hypotheses hqprime hqodd hp
  p_prime := hp
  q_dvd_p_sub_one := by
    use 2
    omega
  c_eq_config := rfl
  u_max_pos := sg_u_prime_one_pos hp
  u_max_lt_one := sg_u_prime_one_lt_one hp
  z_max_lt_one := sg_zmax_lt_one hqprime
  u_upper := fun r a hrprime hqr hexp ha =>
    sg_u_bound hqprime hqodd hp hrprime hqr hexp ha
  u_upper_eq := fun r a hrprime hqr hexp ha heq =>
    sg_u_bound_eq hqprime hqodd hp hrprime hqr hexp ha heq
  z_upper := fun s d hsodd hsmin hq2s hds hdne =>
    sg_z_bound hqprime hqodd hsodd hsmin hq2s hds hdne
  z_upper_eq := fun s d hsodd hsmin hq2s hds hdne heq =>
    sg_z_bound_eq hqprime hqodd hsodd hsmin hq2s hds hdne heq


universe u

/-! ## The sharp Sophie Germain theorem -/

/-- The complete sharp bound and equality classification for every Sophie
Germain prime.  The `q = 2` case is vacuous in the odd-order scope: smallest
prime divisor `2` would make the group order even. -/
theorem sophieGermain_sharp (q : ℕ) (hq : q.Prime) (hp : (2 * q + 1).Prime)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ sgBound q ∧
      (psiRatio G = sgBound q ↔ IsCyclicPrimePowerExtremalAt q (2 * q + 1) G) := by
  intro hodd hqmin hq2 hnn
  by_cases hqeq2 : q = 2
  · have hqmin2 : (Fintype.card G).minFac = 2 := by
      simpa [hqeq2] using hqmin
    have h2dvd : 2 ∣ Fintype.card G := by
      rw [← hqmin2]
      exact Nat.minFac_dvd _
    exact False.elim (hodd h2dvd)
  · have HE : Q2EqualityHypothesesV2 q (2 * q + 1) (sgBound q) :=
      sg_equality_hypotheses hq hqeq2 hp
    exact ⟨parametric_bound_v2 HE.base G hodd hqmin hq2 hnn,
      cyclicPrimePower_equality_iff_at_v2 HE G hodd hqmin hq2 hnn⟩

/-- The Sophie Germain bound is attained by the standard kernel-order-`q`
configuration.  As with the sharp theorem, the odd-prime hypothesis excludes
only the vacuous even-scope case `q = 2`. -/
theorem sophieGermain_attained (q : ℕ) (hq : q.Prime) (hp : (2 * q + 1).Prime)
    (hqodd : q ≠ 2) [NeZero q] [NeZero (2 * q + 1)] :
    ∃ E : CyclicPrimePowerConfig (2 * q + 1) q,
      Nat.card E.action.ker = q ∧
        ¬ 2 ∣ Fintype.card E.group ∧
        (Fintype.card E.group).minFac = q ∧
        q ^ 2 ∣ Fintype.card E.group ∧
        ¬ Group.IsNilpotent E.group ∧
        psiRatio E.group = sgBound q := by
  have hqdiv : q ∣ (2 * q + 1) - 1 := by
    use 2
    omega
  obtain ⟨E⟩ := exists_cyclicPrimePowerConfig hp hq hqdiv
  obtain ⟨hoddE, hminE, hq2E, hnnE⟩ := E.group_in_scope hp hq hqodd hqdiv
  refine ⟨E, card_cyclicPrimePowerAction_ker hq E.alpha E.alpha_order,
    hoddE, hminE, hq2E, hnnE, ?_⟩
  exact E.psiRatio_group_formula hp hq hqdiv

/-- The first Sophie Germain value is the residual `q = 3` constant. -/
theorem sgBound_three : sgBound 3 = 679 / 2623 := by
  rw [sgBound_closed_form Nat.prime_three Nat.prime_seven]
  norm_num

end PsiQ2
