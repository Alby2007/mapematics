import Mathlib

theorem structural_tower_finite {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Finite R S] [Module.Finite S T] :
    Module.Finite R T := by exact?
