import Mathlib

theorem tower_law_rings {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Free R S] [Module.Free S T] [Module.Finite R S] [Module.Finite S T] :
    Module.finrank R T = Module.finrank S T * Module.finrank R S := by exact?
