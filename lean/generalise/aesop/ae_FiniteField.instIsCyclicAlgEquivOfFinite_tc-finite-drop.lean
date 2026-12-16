import Mathlib

-- @@FiniteField.instIsCyclicAlgEquivOfFinite|tc-finite-drop
example : ∀ (K : Type*) (L : Type*) [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L], IsCyclic Gal(L/K) := by aesop?
