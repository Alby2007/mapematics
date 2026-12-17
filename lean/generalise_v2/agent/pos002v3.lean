import Mathlib

theorem int_three_dvd_consec (n : ℤ) : (3 : ℤ) ∣ (n + 2) * (n + 1) * n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℤ, r = n % 3 ∧ n = 3 * q + n % 3 :=
    ⟨n / 3, n % 3, rfl, (Int.ediv_add_emod n 3).symm⟩
  have hr2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr2 with h | h | h <;> rw [h] <;> use (3 * q * q + 3 * q + q + (if r' : True then 0 else 0)) <;> omega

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
