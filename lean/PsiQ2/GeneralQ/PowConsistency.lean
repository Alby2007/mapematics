import PsiQ2.GeneralQ.PowFrontier

/-!
# Consistency of the `qᵏ` theorem with the `q²` theorem (GT Brief 15)

At `k = 2` the configuration maximum is the one of the earlier theorem, by
arithmetic, so the bound of `generalQ_sharp` follows from
`generalQ_sharp_pow`.
-/

namespace PsiQ2

universe u

/-- At `k = 2` the configuration values are those of the `q²` theorem. -/
theorem isPowConfigurationValue_two_iff {q : ℕ} {v : ℚ} :
    IsPowConfigurationValue q 2 v ↔ IsGeneralQConfigurationValue q v := by
  simp only [IsPowConfigurationValue, powConfigValue_two]
  exact Iff.rfl

/-- At `k = 2` the configuration maximum is that of the `q²` theorem. -/
theorem isPowConfigMax_two_iff {q : ℕ} {c : ℚ} : IsPowConfigMax q 2 c ↔ IsConfigMax q c := by
  simp only [IsPowConfigMax, isPowConfigurationValue_two_iff]
  exact Iff.rfl

/-- The bound of `generalQ_sharp`, obtained from `generalQ_sharp_pow`. -/
theorem generalQ_bound_of_pow (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c) (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q ^ 2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) : psiRatio G ≤ c :=
  (generalQ_sharp_pow q 2 hq h3 one_le_two c (isPowConfigMax_two_iff.mpr hc) G
    hodd hqmin hq2 hnn).1

end PsiQ2
