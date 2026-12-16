import Mathlib

theorem unification_finrank_extensionality {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (T U : Subalgebra R S) [Module.Free R T] [Module.Free R U]
    (hle : T ≤ U) (hfin : Module.finrank R T = Module.finrank R U) :
    T = U := by exact?
