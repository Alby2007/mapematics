import Mathlib
open Polynomial

-- pos24 iter2: instance-level refutation — x = 1/2 in Q over Z (instance satisfies
-- all frozen hypotheses: Z is a domain, Q is a ring, algebra Z Q exists)

theorem pos24_refutation :
    ¬ (∀ (x : ℚ) {p : Polynomial ℤ}, (Polynomial.aeval x) p = 0 → minpoly ℤ x ∣ p) := by
  intro h
  have hnoint : ¬ IsIntegral ℤ (1/2 : ℚ) := by
    intro hi
    rw [IsIntegrallyClosedIn.isIntegral_iff] at hi
    obtain ⟨y, hy⟩ := hi
    have hq : (y : ℚ) = 1/2 := by exact_mod_cast hy
    have h2 : 2 * y = 1 := by
      have hqq : 2 * (y : ℚ) = 1 := by rw [hq]; norm_num
      exact_mod_cast hqq
    omega
  have hmin : minpoly ℤ (1/2 : ℚ) = 0 := minpoly.eq_zero hnoint
  have hp : (Polynomial.aeval (1/2 : ℚ)) (2 * X - 1 : Polynomial ℤ) = 0 := by
    rw [map_sub, map_mul, aeval_X, map_one, aeval_natCast]
    norm_num
  have hdvd := h (1/2 : ℚ) hp
  rw [hmin, zero_dvd_iff] at hdvd
  have hne : (2 * X - 1 : Polynomial ℤ) ≠ 0 := by
    intro hz
    have hc := congrArg (fun f => f.coeff 0) hz
    simp at hc
  exact hne hdvd
