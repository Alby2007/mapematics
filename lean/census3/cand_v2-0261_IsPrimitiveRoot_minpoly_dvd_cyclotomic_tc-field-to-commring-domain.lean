import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {n : ℕ} {K : Type u_2} [inst : CommRing K] [IsDomain K] {μ : K},
  IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {n : ℕ} {K : Type u_2} [inst : CommRing K] [IsDomain K] {μ : K},
  IsPrimitiveRoot μ n → 0 < n → ∀ [CharZero K], minpoly ℤ μ ∣ Polynomial.cyclotomic n ℤ := by
  aesop
