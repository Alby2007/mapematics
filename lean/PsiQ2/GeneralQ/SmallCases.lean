import PsiQ2.GeneralQ.Equality
import PsiQ2.Parametric.SophieGermain
import PsiQ2.Parametric.Q7
import Mathlib.Tactic.NormNum.Prime

/-!
# The unified form in the two small cases

For `q = 5` and `q = 7`, the previously proved sharp classifications also give
the unified two-shape conclusion.  The reverse direction needs no shape
exclusion: every unified extremal shape attains its configuration value, while
the forward direction uses the older, more precise cyclic classification.
-/

namespace PsiQ2

universe u

/-- At `q = 5`, the configuration maximum is the Sophie Germain value. -/
theorem configMax_eq_q5 {c : ℚ} (hc : IsConfigMax 5 c) :
    c = qConfigValue 5 11 := by
  have hq : Nat.Prime 5 := by norm_num
  apply le_antisymm
  · obtain ⟨G, gi, fi, hscope, hpsi⟩ := configMax_attained hq (by norm_num) hc
    letI := gi
    letI := fi
    obtain ⟨hodd, hmin, hq2, hnn⟩ := hscope
    have hb := (sophieGermain_sharp 5 hq (by norm_num) G hodd hmin hq2 hnn).1
    rw [sgBound] at hb
    norm_num at hb
    rw [hpsi] at hb
    exact hb
  · have hconf : IsGeneralQConfigurationValue 5 (qConfigValue 5 11) := by
      refine Or.inl ⟨11, ?_, ?_, rfl⟩
      all_goals norm_num
    exact hc.2 _ hconf

/-- At `q = 7`, the configuration maximum is the Brief 24 value. -/
theorem configMax_eq_q7 {c : ℚ} (hc : IsConfigMax 7 c) :
    c = qConfigValue 7 29 := by
  have hq : Nat.Prime 7 := by norm_num
  apply le_antisymm
  · obtain ⟨G, gi, fi, hscope, hpsi⟩ := configMax_attained hq (by norm_num) hc
    letI := gi
    letI := fi
    obtain ⟨hodd, hmin, hq2, hnn⟩ := hscope
    have hb := (q7_sharp G hodd hmin hq2 hnn).1
    rw [hpsi] at hb
    exact hb
  · have hconf : IsGeneralQConfigurationValue 7 (qConfigValue 7 29) := by
      refine Or.inl ⟨29, ?_, ?_, rfl⟩
      all_goals norm_num
    exact hc.2 _ hconf

/-- The unified general-`q` conclusion in the Sophie Germain case `q = 5`. -/
theorem generalQ_sharp_q5 (c : ℚ) (hc : IsConfigMax 5 c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 5 →
    5 ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal 5 c G) := by
  intro hodd hmin hq2 hnn
  have hcval := configMax_eq_q5 hc
  have hsharp := sophieGermain_sharp 5 (by norm_num) (by norm_num) G hodd hmin hq2 hnn
  rw [sgBound] at hsharp
  norm_num at hsharp
  rw [← hcval] at hsharp
  refine ⟨hsharp.1, ?_⟩
  constructor
  · intro heq
    have hcyc := hsharp.2.mp heq
    refine Or.inl ⟨11, by norm_num, by norm_num, hcval, hcyc⟩
  · intro hext
    exact psiRatio_eq_of_isGeneralQExtremal (by norm_num) G hext

/-- The unified general-`q` conclusion in the case `q = 7`. -/
theorem generalQ_sharp_q7 (c : ℚ) (hc : IsConfigMax 7 c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 7 →
    7 ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal 7 c G) := by
  intro hodd hmin hq2 hnn
  have hcval := configMax_eq_q7 hc
  have hq2' : 49 ∣ Fintype.card G := by
    norm_num at hq2 ⊢
    exact hq2
  have hsharp := q7_sharp G hodd hmin hq2' hnn
  rw [← hcval] at hsharp
  refine ⟨hsharp.1, ?_⟩
  constructor
  · intro heq
    have hcyc := hsharp.2.mp heq
    refine Or.inl ⟨29, by norm_num, by norm_num, hcval, hcyc⟩
  · intro hext
    exact psiRatio_eq_of_isGeneralQExtremal (by norm_num) G hext

end PsiQ2
