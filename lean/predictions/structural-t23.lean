import Mathlib

set_option maxHeartbeats 800000 in
theorem check_structural_t23 : ∀ (F : Type u_1) (E : Type u_2) [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E],
  solvableByRad F E ≤ Polynomial.instEuclideanDomain F E := by
  exact?
