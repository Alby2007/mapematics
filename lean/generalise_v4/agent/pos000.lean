import Mathlib
open Polynomial

-- pos0: dvd_C_mul weakened field -> commring+domain
-- counterexample: R = Z, a = 2, p = C 2, q = X
-- C 2 | C 2 * X trivially, but C 2 does not divide X (coefficient parity)

example : ¬ (∀ {a : ℤ} {p q : Polynomial ℤ}, a ≠ 0 → (p ∣ Polynomial.C a * q ↔ p ∣ q)) := by
  intro h
  have h2 := h (a := (2 : ℤ)) (p := Polynomial.C (2 : ℤ)) (q := Polynomial.X) (by norm_num)
  have hdvd : (Polynomial.C (2 : ℤ)) ∣ Polynomial.C (2 : ℤ) * Polynomial.X := ⟨Polynomial.X, rfl⟩
  have : (Polynomial.C (2 : ℤ)) ∣ Polynomial.X := h2.mp hdvd
  obtain ⟨m, hm⟩ := this
  have hcoef : (Polynomial.X : Polynomial ℤ).coeff 1 = (Polynomial.C (2 : ℤ) * m).coeff 1 := by rw [hm]
  rw [Polynomial.coeff_C_mul] at hcoef
  rw [Polynomial.coeff_X_one] at hcoef
  -- hcoef : 1 = 2 * m.coeff 1 — impossible in Z
  omega
