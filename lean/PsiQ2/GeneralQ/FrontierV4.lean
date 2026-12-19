import PsiQ2.GeneralQ.EqualityV4
import PsiQ2.GeneralQ.MaximalHypothesesV4
import PsiQ2.Parametric.BoundsV4

/-!
# The `tau` frontier for general `q`

This module assembles the v4 sharp theorem: the only numerical input is
`tau q < c`, where `c` is the maximal configuration value.
-/

namespace PsiQ2

universe u

/-- The sharp general-`q` theorem under the weakened numerical input
`tau q < c`. -/
theorem generalQ_sharp_of_tau (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c) (htau : tau q < c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  intro hodd hqmin hq2 hnn
  have H : Q2HypothesesV4 q c := configMax_hypotheses_v4 hq h5 hc htau
  exact ⟨parametric_bound_v4 H G hodd hqmin hq2 hnn,
    generalQ_equality_iff_v4 hq hc H G hodd hqmin hq2 hnn⟩

end PsiQ2
