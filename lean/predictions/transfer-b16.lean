import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_b16 : ∀ {F : Type u} (E : Type v) [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] {K : Type w} [inst_3 : Field K]
  [inst_4 : Algebra F K] [inst_5 : Algebra E K] [IsScalarTower F E K] (x : K),
  IsSeparable F x → ∀ [IsPurelyInseparable F E], Polynomial.map (algebraMap F E) (Polynomial.content F x) = Polynomial.content E x := by
  exact?
