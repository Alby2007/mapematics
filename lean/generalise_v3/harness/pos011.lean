import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ), (I.degreeLE ↑n).FG := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] [IsNoetherianRing R] (I : Ideal (Polynomial R)) (n : ℕ), (I.degreeLE ↑n).FG := by
  aesop

-- TIER2 Matrix (Fin 2) (Fin 2) (ZMod 2)
example : (I : Ideal (Polynomial Matrix (Fin 2) (Fin 2) (ZMod 2))) (n : ℕ), (I.degreeLE ↑n).FG := by decide

-- TIER2-SKIP subtype of Matrix (Fin 2) (Fin 2) (ZMod 2): type not mechanically insertable