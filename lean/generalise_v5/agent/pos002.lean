import Mathlib
open Polynomial

-- pos2 iter5: numeral ascribed to R, faithful to original mathlib form

theorem pos2_proof : ∀ (R : Type u_1) [inst : CommRing R] [NoZeroDivisors R] [NeZero (2 : R)] (n : ℤ),
    (Polynomial.Chebyshev.T R n).degree = ↑n.natAbs := by
  intro R hcr hnzd hne n
  haveI nontriv : Nontrivial R := ⟨⟨2, 0, hne.out⟩⟩
  haveI leftc : IsLeftCancelMulZero R := ⟨fun {a} ha x y h => by
    have h' : a * x = a * y := h
    have hmul : a * (x - y) = 0 := by rw [mul_sub, h', sub_self]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
    · exact absurd h0 ha
    · exact sub_eq_zero.mp h0⟩
  haveI : IsCancelMulZero R := IsLeftCancelMulZero.to_isCancelMulZero
  haveI : IsDomain R := ⟨⟩
  exact Polynomial.Chebyshev.degree_T R n
