import Mathlib

-- Judson (tower law): If $E$ is a finite extension of $F$ and $K$ is a finite extension of $E$, then $K$ is a finite extension of $F$ and [K:F]= [K:E] [E:F].

set_option maxHeartbeats 800000 in
theorem check_tower_law_p1  (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [FiniteDimensional F E] [FiniteDimensional E K] :
    Module.finrank F E * Module.finrank E K = Module.finrank F K := by
  exact?
