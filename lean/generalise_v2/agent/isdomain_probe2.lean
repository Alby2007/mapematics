import Mathlib

theorem isCancelMulZero_of_noZeroDivisors (R : Type*) [Ring R] [NoZeroDivisors R] :
    IsCancelMulZero R := by
  rw [isCancelMulZero_iff_forall_isRegular]
  intro a ha
  constructor
  · intro x y h
    have h2 : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3
    · exact absurd h3 ha
    · exact sub_eq_zero.mp h3
  · intro x y h
    have h2 : (x - y) * a = 0 := by rw [sub_mul, h, sub_self]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 ha

theorem isDomain_of_noZeroDivisors (R : Type*) [Ring R] [NoZeroDivisors R] [Nontrivial R] :
    IsDomain R := by
  haveI := isCancelMulZero_of_noZeroDivisors R
  exact ⟨⟩
