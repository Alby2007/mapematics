import PsiQ2.GeneralQ.TauArithmetic
import PsiQ2.GeneralQ.ICCertificates

/-!
# The unconditional finite-range v4 theorem

The generated `IC` certificates discharge the numerical hypothesis for every
prime `5 ≤ q ≤ 10000`.
-/

namespace PsiQ2

universe u

/-- The unconditional sharp general-`q` theorem in the certified finite range
`5 ≤ q ≤ 10000`. -/
theorem generalQ_sharp_of_le_N (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
    (hN : q ≤ 10000) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  have hic : IC q := ic_of_le q hq h5 hN
  exact generalQ_sharp_of_IC q hq h5 hic c hc G

/-- Numerically explicit alias for the certified finite range. -/
theorem generalQ_sharp_of_le_10000 (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
    (hN : q ≤ 10000) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) :=
  generalQ_sharp_of_le_N q hq h5 hN c hc G

end PsiQ2
