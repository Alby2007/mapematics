import Mathlib

theorem adjoin_eq_eval_image {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    ∃ (f : Polynomial R →ₐ[R] S), ∀ y, y ∈ Algebra.adjoin R {x} ↔ ∃ p, f p = y := by exact?
