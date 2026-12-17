import Mathlib
-- probe 1: does exact? find anything?
theorem probe14 {K : Type u} [CommRing K] [IsDomain K] {L : Type u_3} [Field L] [Algebra K L] {x : L}
    (hx : IsIntegral K x) : (minpoly K x).natDegree ∣ Module.finrank K L := by
  exact?
