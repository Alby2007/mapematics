import Mathlib

theorem localization_at_prime_local {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    ∃ (_ : IsLocalRing (Localization P.primeCompl)), True := by exact?
