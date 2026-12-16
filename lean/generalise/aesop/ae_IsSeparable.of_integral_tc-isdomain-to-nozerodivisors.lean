import Mathlib

-- @@IsSeparable.of_integral|tc-isdomain-to-nozerodivisors
example : ∀ (F : Type*) [inst : Field F] {K : Type*} [inst_1 : Ring K] [inst_2 : Algebra F K] [NoZeroDivisors K]
  [Algebra.IsIntegral F K] [CharZero F] (x : K), IsSeparable F x := by aesop?
