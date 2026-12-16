import Mathlib

-- ExponentExists.isMulTorsion|tc-group-to-monoid: exponent exists → every element
-- has finite order. Definitionally near-trivial and true for monoids.
theorem exponent_torsion_monoid {G : Type*} [Monoid G] (h : Monoid.ExponentExists G) :
    IsMulTorsion G := by
  obtain ⟨n, hn_pos, hn⟩ := h
  intro x
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hn x⟩
