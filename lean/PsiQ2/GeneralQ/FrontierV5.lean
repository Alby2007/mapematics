import PsiQ2.GeneralQ.EqualityV5
import PsiQ2.GeneralQ.MaximalHypothesesV5
import PsiQ2.Parametric.BoundsV5

/-!
# The sharp theorem for every odd prime `q`

This module assembles the v5 sharp theorem (GT Brief 14).  Unconditional: the
only hypothesis on `c` is that it is the maximal configuration value, which
exists by `exists_configMax`.
-/

namespace PsiQ2

universe u

/-- The sharp bound and equality classification for every odd prime `q`.  `c`
is the maximal configuration value; no further hypothesis on it is used. -/
theorem generalQ_sharp (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  intro hodd hqmin hq2 hnn
  have H : Q2HypothesesV5 q c := configMax_hypotheses_v5 hq h3 hc
  exact ⟨parametric_bound_v5 H G hodd hqmin hq2 hnn,
    generalQ_equality_iff_v5 hq hc H G hodd hqmin hq2 hnn⟩

end PsiQ2
