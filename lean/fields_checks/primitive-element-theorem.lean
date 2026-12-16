import Mathlib

-- Judson (primitive element theorem): Let $E$ be a finite separable extension of a field $F$. Then there exists an $\alpha \in E$ such that $E=F( \alpha )$.

set_option maxHeartbeats 800000 in
theorem check_primitive_element_theorem  (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ α : E, IntermediateField.adjoin F {α} = ⊤ := by
  exact?
