import PsiQ2.GeneralQ.Conditional
import PsiQ2.GeneralQ.SGCertificates

/-!
# The unconditional finite-range general-`q` theorem

The explicitly generated certificates discharge `SGCondition` for primes up to
1000, giving an unconditional sharp theorem in that finite range.
-/

namespace PsiQ2

universe u

/-- The unconditional sharp general-`q` theorem in the certified finite range. -/
theorem generalQ_sharp_le (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hN : q ≤ 1000) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  have hcond : SGCondition q := sgCondition_of_le q hq (by omega) hN
  exact generalQ_sharp_of_sgCondition q hq h11 hcond c hc G

end PsiQ2
