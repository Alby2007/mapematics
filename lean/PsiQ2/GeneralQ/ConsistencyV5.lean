import PsiQ2.GeneralQ.FrontierV5
import PsiQ2.Q3.Equality

/-!
# Agreement of `generalQ_sharp` with `main_sharp` at `q = 3`

`679/2623` is shown to be the maximal configuration value at `q = 3` by
arithmetic alone.  `generalQ_sharp` then gives the bound of `main_sharp`
without using it, and comparing the two equality cases identifies the two
descriptions of the extremal groups.
-/

namespace PsiQ2

universe u

/-- The maximal configuration value at `q = 3`, computed without any group
theoretic bound. -/
theorem isConfigMax_three : IsConfigMax 3 (679 / 2623) := by
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have hval : qConfigValue 3 7 = 679 / 2623 := by
    rw [qConfigValue, u_prime_one_eq h7, psiC_prime_rat (by norm_num : Nat.Prime 3),
      psiC_prime_sq_rat (by norm_num : Nat.Prime 3)]
    norm_num
  refine ⟨Or.inl ⟨7, h7, by norm_num, hval.symm⟩, ?_⟩
  rintro v (⟨p, hp, hdvd, rfl⟩ | ⟨ℓ, p, hℓ, h3ℓ, hp, hdvd, rfl⟩)
  · have h7p : 7 ≤ p := by
      have h2 := hp.two_le
      have hle : 3 ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
      by_contra hlt
      have hp46 : p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hp46 with rfl | rfl | rfl
      · norm_num at hp
      · norm_num at hdvd
      · norm_num at hp
    exact (qConfigValue_antitone_in_prime (by norm_num) h7 hp h7p).trans hval.le
  · have h5ℓ : 5 ≤ ℓ := by
      by_contra hlt
      have : ℓ = 4 := by omega
      subst this
      norm_num at hℓ
    have h11p : 11 ≤ p := by
      have h2 := hp.two_le
      have hle : ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
      have hodd := hp.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      by_contra hlt
      have hp79 : p = 7 ∨ p = 9 := by omega
      rcases hp79 with rfl | rfl
      · have h6 : ℓ ∣ 6 := hdvd
        have hℓ6 : ℓ ≤ 6 := Nat.le_of_dvd (by norm_num) h6
        have : ℓ = 5 ∨ ℓ = 6 := by omega
        rcases this with rfl | rfl
        · norm_num at h6
        · norm_num at hℓ
      · norm_num at hp
    have hu : u p 1 ≤ 11 / 111 := by
      have h := u_prime_one_antitone h11 hp h11p
      rw [u_prime_one_eq h11] at h
      norm_num at h
      exact h
    have hu0 : 0 < u p 1 := sg_u_prime_one_pos hp
    have hψ : (21 : ℚ) ≤ psiC ℓ := by
      rw [psiC_prime_rat hℓ]
      have h : (5 : ℚ) ≤ ℓ := by exact_mod_cast h5ℓ
      nlinarith
    have hfirst : (1 - u p 1) / (psiC ℓ : ℚ) ≤ 1 / 21 :=
      div_le_div₀ zero_le_one (by linarith) (by norm_num) hψ
    rw [sgConfigValue]
    have hnum : (1 : ℚ) / 21 + 11 / 111 ≤ 679 / 2623 := by norm_num
    linarith

/-- `generalQ_sharp` at `q = 3` reproduces the bound and equality value of
`main_sharp`, and the two descriptions of the extremal groups coincide. -/
theorem generalQ_sharp_three (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G ≤ 679 / 2623 ∧
      (psiRatio G = 679 / 2623 ↔ IsGeneralQExtremal 3 (679 / 2623) G) ∧
      (IsGeneralQExtremal 3 (679 / 2623) G ↔ IsExtremal63 G) := by
  have h := generalQ_sharp 3 (by norm_num) le_rfl (679 / 2623) isConfigMax_three G
    hodd h3 (by simpa using h9) hnn
  exact ⟨h.1, h.2, h.2.symm.trans (main_sharp G hodd h3 h9 hnn).2⟩

end PsiQ2
