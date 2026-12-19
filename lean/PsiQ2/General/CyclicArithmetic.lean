import PsiQ2.General.ElementOrderSums
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Arithmetic estimates for cyclic groups
-/

namespace PsiQ2

open Finset
open scoped Finset

/-- **C1.** The exact sum-of-orders formula for cyclic prime powers. -/
theorem psiC_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p + 1) * psiC (p ^ a) = p ^ (2 * a + 1) + 1 := by
  rw [psiC_apply, Nat.sum_divisors_prime_pow hp]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have hphi : Nat.totient ((q + 1) ^ (a + 1)) = (q + 1) ^ a * q := by
        simpa using Nat.totient_prime_pow_succ hp a
      rw [hphi]
      have hppow : (q + 1) ^ (a + 1) * (q + 1) ^ a = (q + 1) ^ (2 * a + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hnext : (q + 1) ^ (2 * (a + 1) + 1) =
          (q + 1) ^ 2 * (q + 1) ^ (2 * a + 1) := by
        rw [show 2 * (a + 1) + 1 = 2 + (2 * a + 1) by omega, pow_add]
      rw [hnext]
      calc
        (q + 1) ^ (2 * a + 1) + 1 +
            (q + 1 + 1) * ((q + 1) ^ (a + 1) * ((q + 1) ^ a * q))
            = (q + 1) ^ (2 * a + 1) + 1 +
              (q + 1 + 1) * ((q + 1) ^ (2 * a + 1) * q) := by
                rw [← hppow]
                ring
        _ = (q + 1) ^ 2 * (q + 1) ^ (2 * a + 1) + 1 := by ring

/-- Cross-multiplied form of the telescoping product inequality
`∏_{x ∈ s} x/(x+1) ≥ min s/(max s + 1)`. -/
lemma finset_min_mul_prod_add_one_le_max_succ_mul_prod (s : Finset ℕ) :
    ∀ h : s.Nonempty,
      s.min' h * ∏ x ∈ s, (x + 1) ≤ (s.max' h + 1) * ∏ x ∈ s, x := by
  classical
  refine Finset.induction_on_max s ?_ ?_
  · intro h
    exact False.elim (Finset.not_nonempty_empty h)
  · intro a s hlt ih hne
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
      rw [mul_comm]
    · have ha_notin : a ∉ s := by
        intro ha
        exact (lt_irrefl a) (hlt a ha)
      have hminlt : s.min' hs < a := hlt _ (Finset.min'_mem s hs)
      have hmaxlt : s.max' hs < a := hlt _ (Finset.max'_mem s hs)
      have hmin : (insert a s).min' hne = s.min' hs := by
        rw [Finset.min'_insert a s hs, min_eq_right hminlt.le]
      have hmax : (insert a s).max' hne = a := by
        rw [Finset.max'_insert a s hs, max_eq_left hmaxlt.le]
      rw [hmin, hmax]
      simp only [Finset.prod_insert ha_notin]
      have ihineq := ih hs
      have hle : s.max' hs + 1 ≤ a := Nat.succ_le_of_lt hmaxlt
      calc
        s.min' hs * ((a + 1) * ∏ x ∈ s, (x + 1))
            = (s.min' hs * ∏ x ∈ s, (x + 1)) * (a + 1) := by ring
        _ ≤ ((s.max' hs + 1) * ∏ x ∈ s, x) * (a + 1) :=
            Nat.mul_le_mul_right (a + 1) ihineq
        _ = (s.max' hs + 1) * ((a + 1) * ∏ x ∈ s, x) := by ring
        _ ≤ a * ((a + 1) * ∏ x ∈ s, x) :=
            Nat.mul_le_mul_right ((a + 1) * ∏ x ∈ s, x) hle
        _ = (a + 1) * (a * ∏ x ∈ s, x) := by ring

lemma primeFactors_min'_eq_minFac {n : ℕ} (hn : 1 < n) :
    n.primeFactors.min' (Nat.nonempty_primeFactors.mpr hn) = n.minFac := by
  let hne := Nat.nonempty_primeFactors.mpr hn
  apply le_antisymm
  · refine Finset.min'_le _ _ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  · have hmem : n.primeFactors.min' hne ∈ n.primeFactors := Finset.min'_mem _ _
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hmem).two_le
      (Nat.dvd_of_mem_primeFactors hmem)

lemma primeFactors_max'_eq_maxPrimeFac {n : ℕ} (hn : 1 < n) :
    n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn) = n.maxPrimeFac := by
  let hne := Nat.nonempty_primeFactors.mpr hn
  apply le_antisymm
  · have hmem : n.primeFactors.max' hne ∈ n.primeFactors := Finset.max'_mem _ _
    exact Nat.le_maxPrimeFac (by omega) (Nat.prime_of_mem_primeFactors hmem)
      (Nat.dvd_of_mem_primeFactors hmem)
  · refine Finset.le_max' _ _ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_maxPrimeFac_of_one_lt hn, Nat.maxPrimeFac_dvd, by omega⟩

lemma minFac_div_maxPrimeFac_succ_le_prod_prime_ratio {n : ℕ} (hn : 1 < n) :
    (n.minFac : ℚ) / (n.maxPrimeFac + 1) ≤
      ∏ p ∈ n.primeFactors, (p : ℚ) / (p + 1) := by
  let hne := Nat.nonempty_primeFactors.mpr hn
  have hnat := finset_min_mul_prod_add_one_le_max_succ_mul_prod n.primeFactors hne
  rw [primeFactors_min'_eq_minFac hn, primeFactors_max'_eq_maxPrimeFac hn] at hnat
  have hcross : (n.minFac : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) + 1) ≤
      ((n.maxPrimeFac : ℚ) + 1) * ∏ p ∈ n.primeFactors, (p : ℚ) := by
    have hcross0 : ((n.minFac * ∏ x ∈ n.primeFactors, (x + 1) : ℕ) : ℚ) ≤
        (((n.maxPrimeFac + 1) * ∏ x ∈ n.primeFactors, x : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hcross0
    exact hcross0
  have hpluspos : 0 < ∏ p ∈ n.primeFactors, ((p : ℚ) + 1) := by
    exact Finset.prod_pos fun p hp => by positivity
  have hpprodpos : 0 < ∏ p ∈ n.primeFactors, (p : ℚ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have hmaxpos : (0 : ℚ) < n.maxPrimeFac + 1 := by positivity
  rw [Finset.prod_div_distrib]
  apply (div_le_div_iff₀ hmaxpos hpluspos).mpr
  linarith

lemma psiC_pos {n : ℕ} (hn : n ≠ 0) : 0 < psiC n := by
  rw [psiC_apply]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  have hterm : 0 < n * n.totient :=
    Nat.mul_pos hnpos (Nat.totient_pos.2 hnpos)
  exact hterm.trans_le (Finset.single_le_sum (f := fun d => d * d.totient) (fun d _ => Nat.zero_le _) hmem)

lemma psiC_prime_pow_lower_ratio {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p : ℚ) ^ (2 * a) * ((p : ℚ) / (p + 1)) ≤ psiC (p ^ a) := by
  have hformula_nat := psiC_prime_pow hp a
  have hformula : ((p : ℚ) + 1) * (psiC (p ^ a) : ℚ) =
      (p : ℚ) ^ (2 * a + 1) + 1 := by
    exact_mod_cast hformula_nat
  have hpos : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hge : (p : ℚ) ^ (2 * a + 1) ≤ (psiC (p ^ a) : ℚ) * ((p : ℚ) + 1) := by
    nlinarith
  calc
    (p : ℚ) ^ (2 * a) * ((p : ℚ) / (p + 1))
        = ((p : ℚ) ^ (2 * a) * (p : ℚ)) / ((p : ℚ) + 1) := by
          rw [← mul_div_assoc]
    _ = (p : ℚ) ^ (2 * a + 1) / ((p : ℚ) + 1) := by
          congr 1
          exact (pow_succ (p : ℚ) (2 * a)).symm
    _ ≤ psiC (p ^ a) := (div_le_iff₀ hpos).mpr hge

/-- The key cross-multiplied polynomial estimate behind `u_bound`. -/
lemma u_bound_cross {r a : ℕ} (hr : 7 ≤ r) (ha : 1 ≤ a) :
    43 * (r : ℚ) ^ a * ((r : ℚ) + 1) ≤
      7 * ((r : ℚ) ^ (2 * a + 1) + 1) := by
  induction a, ha using Nat.le_induction with
  | base =>
      have hrq : (7 : ℚ) ≤ r := by exact_mod_cast hr
      have hfactor : 7 * ((r : ℚ) ^ 3 + 1) - 43 * (r : ℚ) * ((r : ℚ) + 1) =
          ((r : ℚ) - 7) * (7 * (r : ℚ) ^ 2 + 6 * (r : ℚ) - 1) := by
        ring
      have hnonneg : 0 ≤ ((r : ℚ) - 7) * (7 * (r : ℚ) ^ 2 + 6 * (r : ℚ) - 1) := by
        refine mul_nonneg (sub_nonneg.mpr hrq) ?_
        have hsq : 0 ≤ (r : ℚ) ^ 2 := sq_nonneg _
        nlinarith
      rw [pow_one, show 2 * 1 + 1 = 3 by norm_num]
      linarith
  | succ a ha ih =>
      have hrq : (7 : ℚ) ≤ r := by exact_mod_cast hr
      have hr1 : (1 : ℚ) ≤ r := by linarith
      have hpow_nonneg : (0 : ℚ) ≤ (r : ℚ) ^ (2 * a + 2) - 1 := by
        have hpow : (1 : ℚ) ≤ (r : ℚ) ^ (2 * a + 2) := by
          exact one_le_pow₀ hr1
        linarith
      have hstep : 7 * (r : ℚ) ^ (2 * a + 2) + 7 * (r : ℚ) ≤
          7 * (r : ℚ) ^ (2 * (a + 1) + 1) + 7 := by
        have hdifference : (7 * (r : ℚ) ^ (2 * (a + 1) + 1) + 7) -
            (7 * (r : ℚ) ^ (2 * a + 2) + 7 * (r : ℚ)) =
            7 * ((r : ℚ) ^ (2 * a + 2) - 1) * ((r : ℚ) - 1) := by
          rw [show 2 * (a + 1) + 1 = (2 * a + 2) + 1 by omega, pow_succ]
          ring
        have hdiffnonneg : 0 ≤ 7 * ((r : ℚ) ^ (2 * a + 2) - 1) * ((r : ℚ) - 1) := by
          positivity
        linarith
      calc
        43 * (r : ℚ) ^ (a + 1) * ((r : ℚ) + 1)
            = (r : ℚ) * (43 * (r : ℚ) ^ a * ((r : ℚ) + 1)) := by
              rw [pow_succ]
              ring
        _ ≤ (r : ℚ) * (7 * ((r : ℚ) ^ (2 * a + 1) + 1)) := by
              exact mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 7 * (r : ℚ) ^ (2 * a + 2) + 7 * (r : ℚ) := by
              have hpoweq : (r : ℚ) * (r : ℚ) ^ (2 * a + 1) = (r : ℚ) ^ (2 * a + 2) := by
                calc
                  (r : ℚ) * (r : ℚ) ^ (2 * a + 1) = (r : ℚ) ^ (2 * a + 1) * (r : ℚ) := by
                    rw [mul_comm]
                  _ = (r : ℚ) ^ (2 * a + 1 + 1) := by
                    exact (pow_succ (r : ℚ) (2 * a + 1)).symm
                  _ = (r : ℚ) ^ (2 * a + 2) := rfl
              calc
                (r : ℚ) * (7 * ((r : ℚ) ^ (2 * a + 1) + 1))
                    = 7 * ((r : ℚ) * (r : ℚ) ^ (2 * a + 1) + (r : ℚ)) := by ring
                _ = 7 * ((r : ℚ) ^ (2 * a + 2) + (r : ℚ)) := by rw [hpoweq]
                _ = 7 * (r : ℚ) ^ (2 * a + 2) + 7 * (r : ℚ) := by ring
        _ ≤ 7 * ((r : ℚ) ^ (2 * (a + 1) + 1) + 1) := by
              linarith

/-- If an odd prime at least `3` divides `r - 1` for a prime `r > 3`,
then `r` is at least `7`.  This is the arithmetic content behind the small-index
Sylow exclusions at `q = 3`. -/
theorem seven_le_of_odd_prime_dvd_pred {r ℓ : ℕ}
    (hrprime : r.Prime) (hr3 : 3 < r)
    (hℓprime : ℓ.Prime) (hℓge3 : 3 ≤ ℓ) (hdiv : ℓ ∣ r - 1) :
    7 ≤ r := by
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
  have hm1ge6 : 6 ≤ r - 1 := by
    calc
      r - 1 = ℓ * k := hk
      _ ≥ 3 * 2 := Nat.mul_le_mul hℓge3 hkge2
      _ = 6 := by norm_num
  omega


/-- **C4.** The inverse cyclic prime-power ratio is largest at `r = 7`, `a = 1`. -/
theorem u_bound {r a : ℕ} (hp : r.Prime) (hr : 7 ≤ r) (ha : 1 ≤ a) :
    ((r ^ a : ℕ) : ℚ) / psiC (r ^ a) ≤ 7 / 43 := by
  have hrpos_nat : 0 < r := hp.pos
  have hpowpos : 0 < r ^ a := pow_pos hrpos_nat a
  have hpsi_pos_nat : 0 < psiC (r ^ a) := psiC_pos (Nat.ne_of_gt hpowpos)
  have hpsi_pos : (0 : ℚ) < psiC (r ^ a) := by exact_mod_cast hpsi_pos_nat
  have hformula_nat := psiC_prime_pow hp a
  have hformula : ((r : ℚ) + 1) * (psiC (r ^ a) : ℚ) =
      (r : ℚ) ^ (2 * a + 1) + 1 := by
    exact_mod_cast hformula_nat
  have key0 := u_bound_cross (r := r) (a := a) hr ha
  have key : (43 * (r : ℚ) ^ a) * ((r : ℚ) + 1) ≤
      (7 * (psiC (r ^ a) : ℚ)) * ((r : ℚ) + 1) := by
    calc
      (43 * (r : ℚ) ^ a) * ((r : ℚ) + 1)
          = 43 * (r : ℚ) ^ a * ((r : ℚ) + 1) := by ring
      _ ≤ 7 * ((r : ℚ) ^ (2 * a + 1) + 1) := key0
      _ = 7 * (((r : ℚ) + 1) * (psiC (r ^ a) : ℚ)) := by rw [hformula]
      _ = (7 * (psiC (r ^ a) : ℚ)) * ((r : ℚ) + 1) := by ring
  have hcancel : 43 * (r : ℚ) ^ a ≤ 7 * (psiC (r ^ a) : ℚ) := by
    exact (mul_le_mul_iff_left₀ (show (0 : ℚ) < (r : ℚ) + 1 by positivity)).mp key
  rw [div_le_div_iff₀ hpsi_pos (by norm_num)]
  rw [Nat.cast_pow]
  linarith

/-- **C2.** `psiC` is multiplicative on coprime arguments. -/
theorem psiC_mul_coprime {m n : ℕ} (hmn : m.Coprime n) :
    psiC (m * n) = psiC m * psiC n :=
  isMultiplicative_psiAF.map_mul_of_coprime hmn

lemma psiC_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    psiC n = ∏ p ∈ n.primeFactors, psiC (p ^ n.factorization p) := by
  dsimp [psiC]
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization psiAF isMultiplicative_psiAF hn]
  exact Nat.prod_factorization_eq_prod_primeFactors (fun p k => psiAF (p ^ k))

lemma psiC_prime_pow_mono {p : ℕ} (hp : p.Prime) {a b : ℕ} (hba : b ≤ a) :
    psiC (p ^ b) ≤ psiC (p ^ a) := by
  apply Nat.le_of_mul_le_mul_left (c := p + 1) ?_ (Nat.succ_pos p)
  rw [psiC_prime_pow hp, psiC_prime_pow hp]
  exact Nat.add_le_add_right (Nat.pow_le_pow_right hp.pos (by omega)) 1

lemma scaled_adjacent_prime_power_bound {p c : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (h3 : p = 3 → 1 ≤ c) :
    61 * ((p : ℚ) ^ (2 * c + 1) + 1) ≤
      7 * ((p : ℚ) ^ (2 * c + 3) + 1) := by
  have hexp : (p : ℚ) ^ (2 * c + 3) =
      (p : ℚ) ^ (2 * c + 1) * (p : ℚ) ^ 2 := by
    rw [show 2 * c + 3 = (2 * c + 1) + 2 by omega, pow_add]
  rw [hexp]
  by_cases hp3 : p = 3
  · subst p
    have hc : 1 ≤ c := h3 rfl
    have hnatpow : 3 ^ 3 ≤ 3 ^ (2 * c + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : (27 : ℚ) ≤ ((3 : ℕ) : ℚ) ^ (2 * c + 1) := by
      have hpow' : ((3 ^ 3 : ℕ) : ℚ) ≤ (3 : ℚ) ^ (2 * c + 1) := by
        exact_mod_cast hnatpow
      norm_num at hpow'
      exact hpow'
    have hsq : ((3 : ℕ) : ℚ) ^ 2 = 9 := by norm_num
    rw [hsq]
    nlinarith
  · have hp5 : 5 ≤ p := by
      have hmod : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hpodd
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hpq5 : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    have hcoeff : (54 : ℚ) ≤ 7 * (p : ℚ) ^ 2 - 61 := by
      nlinarith [sq_nonneg ((p : ℚ) - 5)]
    have hX1 : (1 : ℚ) ≤ (p : ℚ) ^ (2 * c + 1) := by
      have hp1 : (1 : ℚ) ≤ p := by linarith
      exact one_le_pow₀ hp1
    let X : ℚ := (p : ℚ) ^ (2 * c + 1)
    let C : ℚ := 7 * (p : ℚ) ^ 2 - 61
    have hCX : (54 : ℚ) ≤ X * C := by
      have hCnonneg : 0 ≤ C := by
        dsimp [C]
        linarith
      have hXC : C ≤ X * C := by
        calc
          C = 1 * C := by ring
          _ ≤ X * C := mul_le_mul_of_nonneg_right hX1 hCnonneg
      exact hcoeff.trans hXC
    have hrewrite : 7 * ((p : ℚ) ^ (2 * c + 1) * (p : ℚ) ^ 2 + 1) -
        61 * ((p : ℚ) ^ (2 * c + 1) + 1) = X * C - 54 := by
      dsimp [X, C]
      ring
    nlinarith

lemma sixty_one_mul_psiC_prime_pow_pred_le {p a : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (ha : 1 ≤ a) (h3 : p = 3 → 2 ≤ a) :
    61 * (psiC (p ^ (a - 1)) : ℚ) ≤ 7 * (psiC (p ^ a) : ℚ) := by
  let c := a - 1
  have hccond : p = 3 → 1 ≤ c := by
    intro hp3
    dsimp [c]
    have := h3 hp3
    omega
  have hadj := scaled_adjacent_prime_power_bound hp hpodd hccond
  have hpred0 : ((p : ℚ) + 1) * (psiC (p ^ (a - 1)) : ℚ) =
      (p : ℚ) ^ (2 * (a - 1) + 1) + 1 := by
    exact_mod_cast psiC_prime_pow hp (a - 1)
  have hpa0 : ((p : ℚ) + 1) * (psiC (p ^ a) : ℚ) =
      (p : ℚ) ^ (2 * a + 1) + 1 := by
    exact_mod_cast psiC_prime_pow hp a
  have haeq : a = c + 1 := by
    dsimp [c]
    omega
  have hexp_low : 2 * (a - 1) + 1 = 2 * c + 1 := by
    dsimp [c]
  have hexp_high : 2 * a + 1 = 2 * c + 3 := by omega
  have hscaled : (p + 1 : ℚ) * (61 * (psiC (p ^ (a - 1)) : ℚ)) ≤
      (p + 1 : ℚ) * (7 * (psiC (p ^ a) : ℚ)) := by
    calc
      (p + 1 : ℚ) * (61 * (psiC (p ^ (a - 1)) : ℚ))
          = 61 * (((p : ℚ) + 1) * (psiC (p ^ (a - 1)) : ℚ)) := by ring
      _ = 61 * ((p : ℚ) ^ (2 * c + 1) + 1) := by
        rw [hpred0, hexp_low]
      _ ≤ 7 * ((p : ℚ) ^ (2 * c + 3) + 1) := hadj
      _ = 7 * (((p : ℚ) + 1) * (psiC (p ^ a) : ℚ)) := by
        rw [← hexp_high, ← hpa0]
      _ = (p + 1 : ℚ) * (7 * (psiC (p ^ a) : ℚ)) := by ring
  exact (mul_le_mul_iff_right₀ (show (0 : ℚ) < (p : ℚ) + 1 by positivity)).mp hscaled

lemma sixty_one_mul_psiC_prime_pow_le_of_exp_lt {p a b : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (hba : b < a) (h3 : p = 3 → 2 ≤ a) :
    61 * (psiC (p ^ b) : ℚ) ≤ 7 * (psiC (p ^ a) : ℚ) := by
  have ha : 1 ≤ a := by omega
  have hb_le : b ≤ a - 1 := Nat.le_pred_of_lt hba
  have hmono_nat := psiC_prime_pow_mono hp hb_le
  have hmono : 61 * (psiC (p ^ b) : ℚ) ≤
      61 * (psiC (p ^ (a - 1)) : ℚ) := by
    have hmonoQ : (psiC (p ^ b) : ℚ) ≤ psiC (p ^ (a - 1)) := by
      exact_mod_cast hmono_nat
    exact mul_le_mul_of_nonneg_left hmonoQ (by norm_num)
  exact hmono.trans (sixty_one_mul_psiC_prime_pow_pred_le hp hpodd ha h3)

/-- **C3** (HLM Lemma 2.3(4)). Lower bound for the cyclic value. -/
theorem psiC_lower {n : ℕ} (hn : 1 < n) :
    (n.minFac : ℚ) * (n : ℚ) ^ 2 / (n.maxPrimeFac + 1) ≤ psiC n := by
  have hn0 : n ≠ 0 := by omega
  have hfactor : psiC n = ∏ p ∈ n.primeFactors, psiC (p ^ n.factorization p) :=
    psiC_eq_prod_primeFactors hn0
  have hterm : ∀ p ∈ n.primeFactors,
      (p : ℚ) ^ (2 * n.factorization p) * ((p : ℚ) / (p + 1)) ≤
        psiC (p ^ n.factorization p) := by
    intro p hp
    exact psiC_prime_pow_lower_ratio (Nat.prime_of_mem_primeFactors hp) _
  have hterm_nonneg : ∀ p ∈ n.primeFactors,
      0 ≤ (p : ℚ) ^ (2 * n.factorization p) * ((p : ℚ) / (p + 1)) := by
    intro p hp
    positivity
  have hprod_le :
      (∏ p ∈ n.primeFactors,
          (p : ℚ) ^ (2 * n.factorization p) * ((p : ℚ) / (p + 1))) ≤
        psiC n := by
    calc
      (∏ p ∈ n.primeFactors,
          (p : ℚ) ^ (2 * n.factorization p) * ((p : ℚ) / (p + 1)))
          ≤ ∏ p ∈ n.primeFactors, (psiC (p ^ n.factorization p) : ℚ) :=
            Finset.prod_le_prod₀ hterm_nonneg hterm
      _ = psiC n := by
        exact_mod_cast hfactor.symm
  have hn2prod : (n : ℚ) ^ 2 = ∏ p ∈ n.primeFactors,
      (p : ℚ) ^ (2 * n.factorization p) := by
    have hnat := Nat.prod_primeFactors_pow_factorization hn0
    have hq : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      exact_mod_cast hnat
    calc
      (n : ℚ) ^ 2 = (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) ^ 2 := by
        rw [hq]
      _ = ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ^ 2 := by
        exact (Finset.prod_pow n.primeFactors 2 fun p => (p : ℚ) ^ n.factorization p).symm
      _ = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (2 * n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← pow_mul]
        congr 1
        omega
  have hpsi_lower_factor :
      (n : ℚ) ^ 2 * (∏ p ∈ n.primeFactors, (p : ℚ) / (p + 1)) ≤ psiC n := by
    calc
      (n : ℚ) ^ 2 * (∏ p ∈ n.primeFactors, (p : ℚ) / (p + 1))
          = ∏ p ∈ n.primeFactors,
            (p : ℚ) ^ (2 * n.factorization p) * ((p : ℚ) / (p + 1)) := by
            rw [hn2prod, Finset.prod_mul_distrib]
      _ ≤ psiC n := hprod_le
  have hratio := minFac_div_maxPrimeFac_succ_le_prod_prime_ratio hn
  have hn2nonneg : 0 ≤ (n : ℚ) ^ 2 := by positivity
  have hscaled :
      (n : ℚ) ^ 2 * ((n.minFac : ℚ) / (n.maxPrimeFac + 1)) ≤
        (n : ℚ) ^ 2 * (∏ p ∈ n.primeFactors, (p : ℚ) / (p + 1)) :=
    mul_le_mul_of_nonneg_left hratio hn2nonneg
  calc
    (n.minFac : ℚ) * (n : ℚ) ^ 2 / (n.maxPrimeFac + 1)
        = (n : ℚ) ^ 2 * ((n.minFac : ℚ) / (n.maxPrimeFac + 1)) := by ring
    _ ≤ (n : ℚ) ^ 2 * (∏ p ∈ n.primeFactors, (p : ℚ) / (p + 1)) := hscaled
    _ ≤ psiC n := hpsi_lower_factor

lemma z_bound_cross {s d : ℕ} (hsodd : Odd s) (h9 : 9 ∣ s)
    (hdvd : d ∣ s) (hdne : d ≠ s) :
    61 * (psiC d : ℚ) ≤ 7 * (psiC s : ℚ) := by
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
  have h3cond : ℓ = 3 → 2 ≤ s.factorization ℓ := by
    intro hℓ3
    subst ℓ
    have h9le : Nat.factorization 9 ≤ s.factorization :=
      (Nat.factorization_le_iff_dvd (by norm_num) hs0).mpr h9
    have h93 : Nat.factorization 9 3 = 2 := by
      rw [show 9 = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    have := h9le 3
    omega
  have hstrict : 61 * fb ≤ 7 * fa := by
    dsimp [fa, fb]
    exact sixty_one_mul_psiC_prime_pow_le_of_exp_lt hℓprime hℓne2 hlt h3cond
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
  have hprod_compare : 61 * (fb * Rb) ≤ 7 * (fa * Ra) := by
    calc
      61 * (fb * Rb) ≤ 61 * (fb * Ra) := by
        have hresfb : fb * Rb ≤ fb * Ra :=
          mul_le_mul_of_nonneg_left hres hfbn
        exact mul_le_mul_of_nonneg_left hresfb (by norm_num)
      _ = (61 * fb) * Ra := by ring
      _ ≤ (7 * fa) * Ra := mul_le_mul_of_nonneg_right hstrict hRan
      _ = 7 * (fa * Ra) := by ring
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

theorem z_bound {s d : ℕ} (hsodd : Odd s) (h9 : 9 ∣ s)
    (hdvd : d ∣ s) (hdne : d ≠ s) :
    (psiC d : ℚ) / psiC s ≤ 7 / 61 := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hpsi_pos : (0 : ℚ) < psiC s := by
    exact_mod_cast psiC_pos hs0
  rw [div_le_div_iff₀ hpsi_pos (by norm_num)]
  have hcross := z_bound_cross hsodd h9 hdvd hdne
  linarith

/-- **C6.** The final linear arithmetic step of the `q²` estimate. -/
theorem final_arith {u z c : ℚ} (hu0 : 0 ≤ u) (hu : u ≤ 7 / 43)
    (_hz0 : 0 ≤ z) (hz : z ≤ 7 / 61) (hc : c ≤ 1) :
    (1 - u) * z + u * c ≤ 679 / 2623 := by
  have hu1 : 0 ≤ 1 - u := by linarith
  have hzmul : (1 - u) * z ≤ (1 - u) * (7 / 61) :=
    mul_le_mul_of_nonneg_left hz hu1
  have hcmul : u * c ≤ u * 1 := mul_le_mul_of_nonneg_left hc hu0
  calc
    (1 - u) * z + u * c ≤ (1 - u) * (7 / 61) + u * 1 := by linarith
    _ ≤ (1 - 7 / 43) * (7 / 61) + (7 / 43) * 1 := by
      have hcoef : 0 ≤ (7 / 61 : ℚ) - z := by linarith
      have hu43 : u ≤ 7 / 43 := hu
      nlinarith
    _ = 679 / 2623 := by norm_num

/-- The rational function occurring in HLM's non-cyclic-group bound. -/
def hlmF (x : ℚ) : ℚ := (x ^ 4 + x ^ 3 - x ^ 2 + 1) / (x ^ 5 + 1)

lemma hlmF_five : hlmF 5 = 121 / 521 := by
  norm_num [hlmF]

/-- Endpoint form of HLM Lemma 2.1 needed in the exceptional index-`r` branch. -/
theorem hlmF_le_121_521 {r : ℕ} (hr : 5 ≤ r) : hlmF r ≤ 121 / 521 := by
  rw [← hlmF_five]
  have hx5 : (5 : ℚ) ≤ r := by exact_mod_cast hr
  have hcubic : (0 : ℚ) ≤ 121 * (r : ℚ) ^ 3 - 37 * (r : ℚ) ^ 2 - 64 * (r : ℚ) + 80 := by
    nlinarith [sq_nonneg ((r : ℚ) - 5)]
  have hdenr : (0 : ℚ) < (r : ℚ) ^ 5 + 1 := by positivity
  have hden5 : (0 : ℚ) < (5 : ℚ) ^ 5 + 1 := by norm_num
  dsimp [hlmF]
  rw [div_le_div_iff₀ hdenr hden5]
  have hfactor : 726 * ((r : ℚ) ^ 5 + 1) -
        ((r : ℚ) ^ 4 + (r : ℚ) ^ 3 - (r : ℚ) ^ 2 + 1) * ((5 : ℚ) ^ 5 + 1) =
      6 * ((r : ℚ) - 5) * ((r : ℚ) + 1) *
        (121 * (r : ℚ) ^ 3 - 37 * (r : ℚ) ^ 2 - 64 * (r : ℚ) + 80) := by
    ring
  have hnonneg : 0 ≤ 726 * ((r : ℚ) ^ 5 + 1) -
        ((r : ℚ) ^ 4 + (r : ℚ) ^ 3 - (r : ℚ) ^ 2 + 1) * ((5 : ℚ) ^ 5 + 1) := by
    rw [hfactor]
    have hr1 : (0 : ℚ) ≤ (r : ℚ) + 1 := by positivity
    have hr50 : (0 : ℚ) ≤ (r : ℚ) - 5 := by linarith
    positivity
  norm_num at hnonneg ⊢
  linarith

/-- The Step 1 numerical inequality at `q = 3` and `c = 679/2623`. -/
theorem q3_step1_arithmetic {r : ℕ} (hrprime : r.Prime) :
    ((r : ℚ) + 1) < 2 * 3 * (r : ℚ) * (679 / 2623 : ℚ) := by
  have hrq : (2 : ℚ) ≤ r := by exact_mod_cast hrprime.two_le
  nlinarith

theorem small_index_param {q : ℕ} {c : ℚ} (hqprime : q.Prime) (hcpos : 0 < c)
    (G : Type*) [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeffinput : ((r : ℚ) + 1) < 2 * q * (r : ℚ) * c)
    (hbig : c < psiRatio G) :
    ∃ x : G, (Fintype.card G : ℚ) / orderOf x < 2 * (r : ℚ) := by
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hn1_ne : n ≠ 1 := by
    intro hn1
    change n.minFac = q at hq
    rw [hn1] at hq
    have hqmin1 : q = 1 := by
      simpa using hq.symm
    exact hqprime.ne_one hqmin1
  have hnprimeq : Nat.Prime n.minFac := Nat.minFac_prime hn1_ne
  have hqdvd : q ∣ n := by
    dsimp [n] at hq ⊢
    rw [← hq]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n := by
    exact lt_of_lt_of_le hqprime.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hpsiC_pos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos hn0
  have hbig' : c * psiC n < psi G := by
    have hbig0 := hbig
    dsimp [psiRatio, n] at hbig0
    exact (lt_div_iff₀ hpsiC_pos).mp hbig0
  have hlower0 := psiC_lower (n := n) hn1
  dsimp [n] at hlower0
  rw [hq, hr] at hlower0
  have hscaled : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) < psi G := by
    have hle := mul_le_mul_of_nonneg_left hlower0 hcpos.le
    exact hle.trans_lt hbig'
  have hnavg : (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) < psi G := by
    have hrewrite : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      ring
    rwa [hrewrite] at hscaled
  have hsum_cast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hconst_lt : ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) <
      ∑ x : G, (orderOf x : ℚ) := by
    have hcard : Fintype.card G = n := rfl
    have hsumconst : ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      simp [hcard]
    rw [hsumconst, ← hsum_cast]
    exact hnavg
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt hconst_lt
  refine ⟨x, ?_⟩
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    change n.maxPrimeFac = r at hr
    rw [← hr]
    exact hmaxprime
  have hrposq : (0 : ℚ) < r := by exact_mod_cast hrprime.pos
  have hr1pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hcoefflinear : (r : ℚ) + 1 < 2 * (r : ℚ) * ((q : ℚ) * c) := by
    ring_nf at hcoeffinput ⊢
    exact hcoeffinput
  have hcoeff : (n : ℚ) <
      (2 * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    apply (lt_div_iff₀ hr1pos).mpr
    have hfactor : ((r : ℚ) + 1) * n < (2 * (r : ℚ) * ((q : ℚ) * c)) * n := by
      exact (mul_lt_mul_iff_left₀ hnpos).mpr hcoefflinear
    calc
      (n : ℚ) * ((r : ℚ) + 1) = ((r : ℚ) + 1) * n := by ring
      _ < (2 * (r : ℚ) * ((q : ℚ) * c)) * n := hfactor
      _ = 2 * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ) := by ring
  have hxpos : (0 : ℚ) < orderOf x := by
    exact_mod_cast orderOf_pos x
  have hxscaled : (2 * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) <
      (2 * (r : ℚ)) * (orderOf x : ℚ) := by
    have h2rpos : (0 : ℚ) < 2 * (r : ℚ) := by positivity
    exact mul_lt_mul_of_pos_left hx h2rpos
  have hlefteq : (2 * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) =
      (2 * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    ring
  have hnlt : (n : ℚ) < (2 * (r : ℚ)) * (orderOf x : ℚ) := by
    rw [hlefteq] at hxscaled
    exact hcoeff.trans hxscaled
  apply (div_lt_iff₀ hxpos).mpr
  exact hnlt


/-- Non-strict parametric averaging estimate. -/
theorem small_index_of_ge_param {q : ℕ} {c : ℚ} (hqprime : q.Prime) (hcpos : 0 < c)
    (G : Type*) [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeffinput : ((r : ℚ) + 1) < 2 * q * (r : ℚ) * c)
    (hge : c ≤ psiRatio G) :
    ∃ x : G, (Fintype.card G : ℚ) / orderOf x < 2 * (r : ℚ) := by
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hn1_ne : n ≠ 1 := by
    intro hn1
    change n.minFac = q at hq
    rw [hn1] at hq
    have hqmin1 : q = 1 := by
      simpa using hq.symm
    exact hqprime.ne_one hqmin1
  have hqdvd : q ∣ n := by
    dsimp [n] at hq ⊢
    rw [← hq]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n := by
    exact lt_of_lt_of_le hqprime.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hpsiC_pos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos hn0
  have hbig' : c * psiC n ≤ psi G := by
    have hge0 := hge
    dsimp [psiRatio, n] at hge0
    exact (le_div_iff₀ hpsiC_pos).mp hge0
  have hlower0 := psiC_lower (n := n) hn1
  dsimp [n] at hlower0
  rw [hq, hr] at hlower0
  have hscaled : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) ≤ psi G := by
    have hle := mul_le_mul_of_nonneg_left hlower0 hcpos.le
    exact hle.trans hbig'
  have hnavg : (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) ≤ psi G := by
    have hrewrite : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      ring
    rwa [hrewrite] at hscaled
  have hsum_cast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hex : ∃ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) ≤ orderOf x := by
    by_contra hnone
    push_neg at hnone
    have hslt : ∑ x : G, (orderOf x : ℚ) <
        ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      exact hnone x
    have hcard : Fintype.card G = n := rfl
    have hsumconst : ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      simp [hcard]
    rw [hsumconst] at hslt
    rw [← hsum_cast] at hslt
    linarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, ?_⟩
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    change n.maxPrimeFac = r at hr
    rw [← hr]
    exact hmaxprime
  have hrposq : (0 : ℚ) < r := by exact_mod_cast hrprime.pos
  have hr1pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hcoefflinear : (r : ℚ) + 1 < 2 * (r : ℚ) * ((q : ℚ) * c) := by
    ring_nf at hcoeffinput ⊢
    exact hcoeffinput
  have hcoeff : (n : ℚ) <
      (2 * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    apply (lt_div_iff₀ hr1pos).mpr
    have hfactor : ((r : ℚ) + 1) * n < (2 * (r : ℚ) * ((q : ℚ) * c)) * n := by
      exact (mul_lt_mul_iff_left₀ hnpos).mpr hcoefflinear
    calc
      (n : ℚ) * ((r : ℚ) + 1) = ((r : ℚ) + 1) * n := by ring
      _ < (2 * (r : ℚ) * ((q : ℚ) * c)) * n := hfactor
      _ = 2 * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ) := by ring
  have hxpos : (0 : ℚ) < orderOf x := by
    exact_mod_cast orderOf_pos x
  have hxscaled : (2 * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) ≤
      (2 * (r : ℚ)) * (orderOf x : ℚ) := by
    have h2rpos : (0 : ℚ) < 2 * (r : ℚ) := by positivity
    exact mul_le_mul_of_nonneg_left hx h2rpos.le
  have hlefteq : (2 * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) =
      (2 * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    ring
  have hnlt : (n : ℚ) < (2 * (r : ℚ)) * (orderOf x : ℚ) := by
    rw [hlefteq] at hxscaled
    exact hcoeff.trans_le hxscaled
  apply (div_lt_iff₀ hxpos).mpr
  exact hnlt



/-- **C7** (draft Step 1). If the normalized element-order sum is large,
some element has cyclic index below twice the largest prime divisor. -/
theorem small_index (G : Type*) [Group G] [Fintype G] {r : ℕ}
    (h3 : (Fintype.card G).minFac = 3)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hbig : (679 / 2623 : ℚ) < psiRatio G) :
    ∃ x : G, (Fintype.card G : ℚ) / orderOf x < 2 * (r : ℚ) := by
  let n : ℕ := Fintype.card G
  have hn1_ne : n ≠ 1 := by
    intro hn1
    change n.minFac = 3 at h3
    rw [hn1] at h3
    norm_num at h3
  have h3dvd : 3 ∣ n := by
    dsimp [n] at h3 ⊢
    rw [← h3]
    exact Nat.minFac_dvd _
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hn1 : 1 < n :=
    lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h3dvd)
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    change n.maxPrimeFac = r at hr
    rw [← hr]
    exact hmaxprime
  exact small_index_param Nat.prime_three (by norm_num) G h3 hr
    (q3_step1_arithmetic hrprime) hbig

/-- The elementary divisibility half of draft Step 3: a positive index below
`2r` that is divisible by the prime `r` must be exactly `r`. -/
lemma zpowers_index_eq_of_dvd_of_lt_two_mul {r m : ℕ} (hr : r.Prime)
    (hmpos : 0 < m) (hdvd : r ∣ m) (hlt : m < 2 * r) : m = r := by
  obtain ⟨k, rfl⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra hk
    have : k = 0 := by omega
    subst k
    simp at hmpos
  have hklt : k < 2 := by
    rw [mul_comm 2 r] at hlt
    exact (Nat.mul_lt_mul_left hr.pos).mp hlt
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one]


/-- The cyclic prime-power weight occurring in the semidirect ratio split. -/
def u (r a : ℕ) : ℚ := ((r ^ a : ℕ) : ℚ) / psiC (r ^ a)

/-- The cardinality of a cyclic group is at most its element-order sum: the
full divisor `n` already contributes `n * φ(n) ≥ n`. -/
lemma card_le_psiC {n : ℕ} (hn : n ≠ 0) : n ≤ psiC n := by
  rw [psiC_apply]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  have htottie : 1 ≤ Nat.totient n := Nat.succ_le_of_lt (Nat.totient_pos.2 hnpos)
  have hterm : n ≤ n * Nat.totient n := by
    calc
      n = n * 1 := by rw [mul_one]
      _ ≤ n * Nat.totient n := Nat.mul_le_mul_left n htottie
  exact le_trans hterm (Finset.single_le_sum (f := fun d => d * d.totient) (fun d _ => Nat.zero_le _) hmem)

lemma u_nonneg (r a : ℕ) : 0 ≤ u r a := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma u_le_one {r a : ℕ} (hr : r.Prime) (ha : 0 < a) : u r a ≤ 1 := by
  have hpowpos : 0 < r ^ a := pow_pos hr.pos a
  have hle_nat : r ^ a ≤ psiC (r ^ a) := card_le_psiC (Nat.ne_of_gt hpowpos)
  have hle : ((r ^ a : ℕ) : ℚ) ≤ (psiC (r ^ a) : ℚ) := by exact_mod_cast hle_nat
  have hpos : (0 : ℚ) < psiC (r ^ a) := by
    exact_mod_cast psiC_pos (Nat.ne_of_gt hpowpos)
  exact (div_le_one hpos).mpr hle

/-- If an odd prime at least `3` divides `r - 1`, then the odd prime `r` is at
least `7`.  This is the numerical content of the noncentralising Step 4b
configuration. -/
lemma seven_le_of_prime_three_le_dvd_pred {r ℓ : ℕ}
    (hrprime : r.Prime) (hqr : 3 < r) (hℓprime : ℓ.Prime) (h3ℓ : 3 ≤ ℓ)
    (hdiv : ℓ ∣ r - 1) : 7 ≤ r := by
  have hrne2 : r ≠ 2 := by omega
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  have hℓne2 : ℓ ≠ 2 := by omega
  have hℓodd : Odd ℓ := hℓprime.odd_of_ne_two hℓne2
  obtain ⟨t, ht⟩ := hrodd
  have hreven : Even (r - 1) := by
    use t
    omega
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    have hrle1 : r ≤ 1 := by omega
    have hrg1 : 1 < r := hrprime.one_lt
    omega
  have hkeven : Even k := by
    by_contra hknoteven
    have hkodd : Odd k := Nat.not_even_iff_odd.mp hknoteven
    have hprododd : Odd (ℓ * k) := Nat.odd_mul.mpr ⟨hℓodd, hkodd⟩
    have hm1odd : Odd (r - 1) := by
      rw [hk]
      exact hprododd
    exact (Nat.not_even_iff_odd.mpr hm1odd) hreven
  have hkge2 : 2 ≤ k := by
    have h2k : 2 ∣ k := even_iff_two_dvd.mp hkeven
    exact Nat.le_of_dvd hkpos h2k
  have hm1ge6 : 6 ≤ r - 1 := by
    calc
      r - 1 = ℓ * k := hk
      _ ≥ 3 * 2 := Nat.mul_le_mul h3ℓ hkge2
      _ = 6 := by norm_num
  omega

/-- The exceptional case-(iii) numerical inequality at `q = 3`. -/
theorem q3_case3_arithmetic {r : ℕ} (hrprime : r.Prime) (hqr : 3 < r) :
    hlmF r ≤ 679 / 2623 := by
  have hrne2 : r ≠ 2 := by omega
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  obtain ⟨k, hk⟩ := hrodd
  have hrge5 : 5 ≤ r := by omega
  exact (hlmF_le_121_521 hrge5).trans (by norm_num : (121 / 521 : ℚ) ≤ 679 / 2623)

/-- The Step 4b numerical inequality at `q = 3` and `c = 679/2623`. -/
theorem q3_step4b_arithmetic (r a s d ℓ : ℕ)
    (hrprime : r.Prime) (hqr : 3 < r) (ha : 0 < a) (hsodd : Odd s)
    (hsmin : s.minFac = 3) (h9s : 9 ∣ s) (hds : d ∣ s) (hdne : d ≠ s)
    (hℓprime : ℓ.Prime) (hqℓ : 3 ≤ ℓ) (hℓquot : ℓ ∣ s / d) (hℓpred : ℓ ∣ r - 1) :
    (1 - u r a) * ((psiC d : ℚ) / psiC s) + u r a ≤ 679 / 2623 := by
  have hrge7 : 7 ≤ r :=
    seven_le_of_prime_three_le_dvd_pred hrprime hqr hℓprime hqℓ hℓpred
  have hu : u r a ≤ 7 / 43 := u_bound hrprime hrge7 (Nat.succ_le_of_lt ha)
  have hz : (psiC d : ℚ) / psiC s ≤ 7 / 61 := z_bound hsodd h9s hds hdne
  have hu0 : 0 ≤ u r a := u_nonneg r a
  have hz0 : 0 ≤ (psiC d : ℚ) / psiC s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfinal := final_arith (u := u r a) (z := (psiC d : ℚ) / psiC s) (c := 1)
    hu0 hu hz0 hz le_rfl
  simpa [mul_one] using hfinal


/-- A positive odd number divisible by `9` has least prime divisor `3`. -/
lemma minFac_eq_three_of_odd_of_nine_dvd {s : ℕ} (hsodd : Odd s) (h9 : 9 ∣ s) :
    s.minFac = 3 := by
  have hsne1 : s ≠ 1 := by
    intro hs1
    rw [hs1] at h9
    norm_num at h9
  have hmfprime : (s.minFac).Prime := Nat.minFac_prime hsne1
  have hmfdvd : s.minFac ∣ s := Nat.minFac_dvd s
  have hmfne2 : s.minFac ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ s := by
      rw [← h2]
      exact hmfdvd
    exact hsodd.not_two_dvd_nat h2dvd
  have hlower : 3 ≤ s.minFac := by
    have h2le : 2 ≤ s.minFac := hmfprime.two_le
    omega
  have h3dvds : 3 ∣ s := dvd_trans (by norm_num : 3 ∣ 9) h9
  have hupper : s.minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3dvds
  exact le_antisymm hupper hlower

end PsiQ2
