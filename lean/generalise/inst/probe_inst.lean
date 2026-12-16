import Mathlib

-- typeclass-instance candidates: test with inferInstance / instance synthesis

-- Ideal.Quotient.instRingQuotient weakened: does Ring (R ⧸ I) exist for [Ring R]?
-- expected TRUE — mathlib's instance is already stated for rings generally
example {R : Type} [Ring R] (I : Ideal R) : Ring (R ⧸ I) := inferInstance

-- Ideal.Quotient.commRing weakened: CommRing (R ⧸ I) for [Ring R]? — expected FALSE
-- (instance synthesis should fail — no such instance exists)

-- Subgroup.toCommGroup glue — SubgroupClass instance at group level — synthesis check
example {G : Type} [Group G] : SubgroupClass (Subgroup G) G := inferInstance

-- RingHomCompTriple.ids at Ring level
example {R : Type} [Ring R] : RingHomCompTriple (RingHom.id R) (RingHom.id R) (RingHom.id R) := inferInstance
