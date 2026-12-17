import Mathlib
open Polynomial

-- pos24: counterexample — x = 1/2 in Q over Z. (2X - 1) annihilates it, but minpoly Z (1/2) = 0
-- since 1/2 is not integral over Z (Z integrally closed in Q). Then 0 ∣ 2X - 1 is false.

theorem pos24_refutation :
    ¬ (∀ (A : Type u_1) {B : Type u_2} [inst : CommRing A] [IsDomain A] [inst_1 : Ring B] [inst_2 : Algebra A B]
       (x : B) {p : Polynomial A}, (Polynomial.aeval x) p = 0 → minpoly A x ∣ p) := by
  intro h
  have hnoint : ¬ IsIntegral ℤ (1/2 : ℚ) := by
    intro hi
    rw [IsIntegrallyClosedIn.isIntegral_iff] at hi
    obtain ⟨y, hy⟩ := hi
    have hq : (y : ℚ) = 1/2 := hy
    have h2 : 2 * y = 1 := by
      have hqq : 2 * (y : ℚ) = 1 := by rw [hq]; norm_num
      exact_mod_cast hqq
    omega
  have hmin : minpoly ℤ (1/2 : ℚ) = 0 := minpoly.eq_zero hnoint
  have hp : (Polynomial.aeval (1/2 : ℚ)) (2 * X - 1 : Polynomial ℤ) = 0 := by
    simp [map_sub, map_mul, map_one]
    ring
  have hdvd := h ℤ (1/2 : ℚ) hp
  rw [hmin] at hdvd
  -- 0 ∣ p means p = 0, but 2X - 1 ≠ 0
  rw [zero_dvd_iff] at hdvd
  have : (2 * X - 1 : Polynomial ℤ) ≠ 0 := by
    intro hz
    have hc := congrArg (fun f => f.coeff 0) hz
    simp at hc
  exact this hdvd
