import Mathlib

-- Con.subgroup._proof_3|tc-group-to-monoid — VERIFIED by exact?:
theorem con_refl_monoid {G : Type*} [Monoid G] (c : Con G) : c 1 1 :=
  (Con.eq c).mp rfl

-- Con.subgroup._proof_1|tc-group-to-monoid: multiplicative closure of the
-- kernel-class in a monoid — manual proof: congruences respect multiplication
theorem con_mul_closure_monoid {G : Type*} [Monoid G] (c : Con G) {a b : G}
    (ha : a ∈ {x | c x 1}) (hb : b ∈ {x | c x 1}) : a * b ∈ {x | c x 1} := by
  have h : c (a * b) (1 * 1) := c.mul ha hb
  rwa [one_mul] at h

-- Con.subgroup._proof_2|tc-group-to-divisionmonoid: inverse closure.
-- MATHEMATICALLY BLOCKED at divisionmonoid level: DivisionMonoid is the common
-- ancestor of Group and GroupWithZero — inv_mul_cancel is NOT an axiom and does
-- not hold in general (0⁻¹ = 0 in GroupWithZero). The inverse-closure property
-- of congruence kernels is therefore a genuine group→divisionmonoid boundary
-- candidate; outcome open (see findings-9).

-- same two in divisionmonoid for completeness
theorem con_mul_closure_divisionmonoid {G : Type*} [DivisionMonoid G] (c : Con G) {a b : G}
    (ha : a ∈ {x | c x 1}) (hb : b ∈ {x | c x 1}) : a * b ∈ {x | c x 1} := by
  have h : c (a * b) (1 * 1) := c.mul ha hb
  rwa [one_mul] at h
