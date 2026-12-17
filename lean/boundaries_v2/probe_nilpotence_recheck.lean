import Mathlib

open Matrix

theorem control_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

-- the product entry-by-entry, evaluated via the definition of matrix multiplication
-- on finite types; mul_apply unfolds to a Finset sum over Fin 2 which decide handles
theorem uppertri_nilpotent_rechecked :
    (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * ![![0, 1], ![0, 0]] = 0 := by
  have e00 : (0 : ZMod 2) * 0 + 1 * 0 = 0 := by decide
  have e01 : (0 : ZMod 2) * 1 + 1 * 0 = 0 := by decide
  have e10 : (0 : ZMod 2) * 0 + 0 * 0 = 0 := by decide
  have e11 : (0 : ZMod 2) * 1 + 0 * 0 = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> decide
