import Mathlib

-- @@FiniteField.nonempty_algHom_iff_finrank_dvd|tc-finite-drop
example : ∀ {F : Type*} {K : Type*} {L : Type*} [inst : Field F] [inst_1 : Field K] [inst_2 : Algebra F K]
  [inst_3 : Field L] [inst_4 : Algebra F L], Nonempty (K →ₐ[F] L) ↔ Module.finrank F K ∣ Module.finrank F L := by exact?
