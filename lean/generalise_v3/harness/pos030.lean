import Mathlib

-- TIER1-EXACT
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  exact?

-- TIER1-AESOP
example : ∀ {R : Type u} [inst : Ring R] {p : Polynomial R} [IsDomain R], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by
  aesop

-- TIER2 Matrix (Fin 2) (Fin 2) (ZMod 2)
example : {p : Polynomial Matrix (Fin 2) (Fin 2) (ZMod 2)} [IsDomain Matrix (Fin 2) (Fin 2) (ZMod 2)], Irreducible p → p.natDegree ≠ 1 → p.IsRoot = ⊥ := by decide

-- TIER2-SKIP subtype of Matrix (Fin 2) (Fin 2) (ZMod 2): type not mechanically insertable