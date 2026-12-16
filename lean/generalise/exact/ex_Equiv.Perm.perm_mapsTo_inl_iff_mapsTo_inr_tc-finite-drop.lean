import Mathlib

-- @@Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr|tc-finite-drop
example : ∀ {m : Type*} {n : Type*} [Finite n] (σ : Equiv.Perm (m ⊕ n)),
  Set.MapsTo (⇑σ) (Set.range Sum.inl) (Set.range Sum.inl) ↔ Set.MapsTo (⇑σ) (Set.range Sum.inr) (Set.range Sum.inr) := by exact?
