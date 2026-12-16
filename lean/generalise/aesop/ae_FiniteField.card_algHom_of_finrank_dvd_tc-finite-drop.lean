import Mathlib

-- @@FiniteField.card_algHom_of_finrank_dvd|tc-finite-drop
example : ∀ {F : Type*} {K : Type*} {L : Type*} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L] [inst_6 : Finite K],
  Module.finrank F K ∣ Module.finrank F L → Fintype.card (K →ₐ[F] L) = Module.finrank F K := by aesop?
