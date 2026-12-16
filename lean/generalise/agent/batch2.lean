import Mathlib

-- InvMemClass.coe_inv|tc-group-to-divisionmonoid:
example {G : Type*} [DivisionMonoid G] {S : Type*} {H : S} [SetLike S G] [SubgroupClass S G] (x : ↥H) :
    ↑x⁻¹ = (↑x : G)⁻¹ := by exact?

-- Set.injOn_iff_map_eq_one divisionmonoid version — probe truth first
