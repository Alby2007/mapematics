import Mathlib

-- @@Polynomial.isCoprime_iff_aeval_ne_zero|tc-commring-to-ring
example : ∀ {K : Type v} [inst : Field K] (f g : Polynomial K),
  IsCoprime f g ↔
    ∀ {A : Type v} [inst_1 : Ring A] [IsDomain A] [inst_3 : Algebra K A] (a : A),
      (Polynomial.aeval a) f ≠ 0 ∨ (Polynomial.aeval a) g ≠ 0 := by exact?
