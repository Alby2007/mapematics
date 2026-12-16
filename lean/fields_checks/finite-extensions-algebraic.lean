import Mathlib

-- Judson (finite extensions algebraic): Every finite extension field $E$ of a field $F$ is an algebraic extension.

set_option maxHeartbeats 800000 in
theorem check_finite_extensions_algebraic  (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    Algebra.IsAlgebraic F E := by
  exact?
