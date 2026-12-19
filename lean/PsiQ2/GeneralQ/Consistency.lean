import PsiQ2.GeneralQ.Conditional
import PsiQ2.Parametric.Q13
import PsiQ2.Parametric.Q17Equality

/-!
# Numerical consistency of the general configuration maximum

The finite-`q` sharp theorems imply upper bounds for every configuration
group, hence for the configuration maximum itself.  This module records the
two consistency values required at `q = 13` and `q = 17`.
-/

namespace PsiQ2

/-- At `q = 13`, the configuration maximum agrees with the Brief 24 constant. -/
theorem configMax_eq_q13 {c : ℚ} (hc : IsConfigMax 13 c) :
    c = qConfigValue 13 53 := by
  have hq : Nat.Prime 13 := by norm_num
  apply le_antisymm
  · obtain ⟨G, gi, fi, hscope, hpsi⟩ := configMax_attained hq (by norm_num) hc
    letI := gi
    letI := fi
    obtain ⟨hodd, hmin, hq2, hnn⟩ := hscope
    have hb := (q13_sharp G hodd hmin hq2 hnn).1
    rw [hpsi] at hb
    exact hb
  · have hconf : IsGeneralQConfigurationValue 13 (qConfigValue 13 53) := by
      refine Or.inl ⟨53, ?_, ?_, rfl⟩
      · norm_num
      · norm_num
    exact hc.2 _ hconf

/-- At `q = 17`, the configuration maximum agrees with the switched constant. -/
theorem configMax_eq_q17 {c : ℚ} (hc : IsConfigMax 17 c) :
    c = 25945 / 1096641 := by
  have hq : Nat.Prime 17 := by norm_num
  apply le_antisymm
  · obtain ⟨G, gi, fi, hscope, hpsi⟩ := configMax_attained hq (by norm_num) hc
    letI := gi
    letI := fi
    obtain ⟨hodd, hmin, hq2, hnn⟩ := hscope
    have hb := (q17_sharp G hodd hmin hq2 hnn).1
    rw [hpsi] at hb
    exact hb
  · have hconf : IsGeneralQConfigurationValue 17 (sgConfigValue 23 47) := by
      refine Or.inr ⟨23, 47, ?_, ?_, ?_, ?_, rfl⟩
      all_goals norm_num
    have hle : sgConfigValue 23 47 ≤ c := hc.2 _ hconf
    have hval : sgConfigValue 23 47 = 25945 / 1096641 := by
      rw [sgConfigValue, u_prime_one_eq (by norm_num : Nat.Prime 47),
        psiC_prime_rat (by norm_num : Nat.Prime 23)]
      norm_num
    rw [hval] at hle
    exact hle

end PsiQ2
