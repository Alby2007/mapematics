import Mathlib

open Matrix

-- Counterexample to u-semiconj in M2(ZMod 2), found by exhaustive enumeration:
-- a = x = !![0,0;0,1], y = !![0,0;1,1], z = !![0,1;0,0].
-- Hypothesis holds: a*x = y*a = e22. But subtraction does not preserve
-- semiconjugation: (a-z)(x-z) = !![0,1;0,1] while (y-z)(a-z) = !![0,1;0,0].
theorem semiconj_counterexample :
    ∃ (a x y z : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      SemiconjBy a x y ∧
      ¬ (SemiconjBy (a * z) (x * z) (y * z) ∧ SemiconjBy (a - z) (x - z) (y - z)) := by
  refine ⟨!![0, 0; 0, 1], !![0, 0; 0, 1], !![0, 0; 1, 1], !![0, 1; 0, 0], ?_, ?_⟩
  · show !![0, 0; 0, 1] * !![0, 0; 0, 1] = !![0, 0; 1, 1] * !![0, 0; 0, 1]
    decide
  · rintro ⟨-, h2⟩
    change (!![0, 0; 0, 1] - !![0, 1; 0, 0]) * (!![0, 0; 0, 1] - !![0, 1; 0, 0]) =
         (!![0, 0; 1, 1] - !![0, 1; 0, 0]) * (!![0, 0; 0, 1] - !![0, 1; 0, 0]) at h2
    -- evaluate the subtractions first, then the products
    have hs1 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) - !![0, 1; 0, 0] = !![0, 1; 0, 1] := by decide
    have hs2 : (!![0, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) - !![0, 1; 0, 0] = !![0, 1; 1, 1] := by decide
    rw [hs1, hs2] at h2
    have hp1 : (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 1] = !![0, 1; 0, 1] := by decide
    have hp2 : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 1] = !![0, 1; 0, 0] := by decide
    rw [hp1, hp2] at h2
    -- h2 : !![0,1;0,1] = !![0,1;0,0]; entry (1,1) gives 1 = 0 in ZMod 2
    exact one_ne_zero (congrFun (congrFun h2 1) 1)
