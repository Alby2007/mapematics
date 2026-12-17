import Mathlib

-- pos002: 3 divides (n+2)(n+1)n in any commutative ring — integer divisibility cast down.
-- Among three consecutive integers one is divisible by 3.
theorem int_three_dvd_consec (n : ℤ) : (3 : ℤ) ∣ (n + 2) * (n + 1) * n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have : (3 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero h
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left this _) _
  · have h1 : (3 : ℤ) ∣ (n + 2) := by
      have : (n + 2) % 3 = 0 := by omega
      exact Int.dvd_of_emod_eq_zero this
    exact Dvd.dvd.mul_right this _
  · have h1 : (3 : ℤ) ∣ (n + 1) := by
      have : (n + 1) % 3 = 0 := by omega
      exact Int.dvd_of_emod_eq_zero this
    exact (Dvd.dvd.mul_left h1 _).mul_right _

theorem pos002_dvd {R : Type*} [CommRing R] (n : ℤ) :
    (3 : R) ∣ ((n : R) + 2) * ((n : R) + 1) * (n : R) := by
  obtain ⟨k, hk⟩ := int_three_dvd_consec n
  use (k : R)
  have hcast : ((n : R) + 2) * ((n : R) + 1) * (n : R) = (((n + 2) * (n + 1) * n : ℤ) : R) := by
    push_cast
    ring
  rw [hcast, hk]
  push_cast
  ring
