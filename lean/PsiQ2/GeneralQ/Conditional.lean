import PsiQ2.GeneralQ.SGCondition
import PsiQ2.GeneralQ.Equality

/-!
# The conditional general-`q` theorem

Apart from the explicitly isolated prime condition `SGCondition`, this module
gives the complete sharp bound and equality classification for `11 ≤ q`.
-/

namespace PsiQ2

universe u

/-- The conditional sharp general-`q` theorem.  Apart from the explicit finite
prime condition `SGCondition q`, all group-theoretic input is proved. -/
theorem generalQ_sharp_of_sgCondition (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hcond : SGCondition q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  intro hodd hqmin hq2 hnn
  have hstep : (q : ℚ) + 3 < 4 * q * (q + 2) * c :=
    step1_of_sgCondition hq (by omega) hcond hc
  have H : Q2HypothesesV3 q c := configMax_hypotheses hq h11 hc hstep
  exact ⟨parametric_bound_v3 H G hodd hqmin hq2 hnn,
    generalQ_equality_iff hq hc H G hodd hqmin hq2 hnn⟩

/-- Under `SGCondition`, the proved sharp bound entails the previously stated
general-`q` conjecture.  The conjecture records only the inequality, so its
statement matches the first component of the sharp theorem exactly. -/
theorem generalQConjecture_of_sgCondition (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hcond : SGCondition q) : GeneralQConjecture q := by
  have hqodd : q ≠ 2 := by omega
  obtain ⟨c, hc⟩ := exists_configMax hq hqodd
  refine ⟨c, hc, ?_⟩
  intro G hgr hfin hscope
  exact (generalQ_sharp_of_sgCondition q hq h11 hcond c hc G
    hscope.1 hscope.2.1 hscope.2.2.1 hscope.2.2.2).1

end PsiQ2
