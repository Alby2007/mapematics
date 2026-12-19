import PsiQ2.General.CyclicArithmetic
import Mathlib.GroupTheory.Nilpotent

/-!
# Definitions for the general-`q` conjectural interface

This module is intentionally definitions-only.  It records the numerical
values of the two restricted extremal configurations appearing in the
reviewer's general-`q` calculation, and uses them to encode the resulting
conjectural bound.  Nothing here is a theorem about general `q`, and
`GeneralQConjecture` is a conjecture statement, not a proved assertion.
-/

namespace PsiQ2

universe u

/-- The value of `psiRatio` for a faithful prime-prime configuration
`C_p ⋊ C_ℓ`, equivalently for that configuration multiplied by a coprime
cyclic factor.  If `u = p / ψ(C_p)`, the semidirect calculation gives
`(1 - u) / ψ(C_ℓ) + u`; since `ψ(C_ℓ) = ℓ² - ℓ + 1` for prime `ℓ`, this is
the formula appearing in the restricted general-`q` calculation. -/
def sgConfigValue (ℓ p : ℕ) : ℚ :=
  (1 - u p 1) / (psiC ℓ : ℚ) + u p 1

/-- The value of `psiRatio` for the cyclic prime-power configuration
`C_p ⋊ C_{q²}` whose action has kernel of order `q`. -/
def qConfigValue (q p : ℕ) : ℚ :=
  (1 - u p 1) * ((psiC q : ℚ) / psiC (q ^ 2)) + u p 1

/-- The group-theoretic scope for smallest prime `q`: odd order, smallest
prime factor `q`, divisibility by `q²`, and non-nilpotence. -/
def GeneralQScope (q : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ¬ 2 ∣ Fintype.card G ∧
    (Fintype.card G).minFac = q ∧
    q ^ 2 ∣ Fintype.card G ∧
    ¬ Group.IsNilpotent G

/-- `v` is the value of a cyclic prime-power configuration for `q`.  The
divisibility condition is the arithmetic form of `p ≡ 1 [MOD q]` for positive
`p`. -/
def IsQConfigurationValue (q : ℕ) (v : ℚ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ v = qConfigValue q p

/-- `v` is the value of a faithful prime-prime configuration allowed by
smallest prime `q`.  The strict inequality is essential: the complementary
cyclic `q²` factor is coprime to `C_p ⋊ C_ℓ` only when `ℓ ≠ q`. -/
def IsSGConfigurationValue (q : ℕ) (v : ℚ) : Prop :=
  ∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ v = sgConfigValue ℓ p

/-- A value of either restricted extremal configuration relevant to `q`. -/
def IsGeneralQConfigurationValue (q : ℕ) (v : ℚ) : Prop :=
  IsQConfigurationValue q v ∨ IsSGConfigurationValue q v

/-- `M` is the maximum of the two families of restricted configuration values.
The maximum is encoded explicitly, rather than through a supremum, so the
statement includes the claim that such a maximizing configuration value
exists. -/
def IsGeneralQConfigurationMaximum (q : ℕ) (M : ℚ) : Prop :=
  IsGeneralQConfigurationValue q M ∧
    ∀ v : ℚ, IsGeneralQConfigurationValue q v → v ≤ M

/-- The general-`q` conjecture arising from the reviewer's restricted
configuration calculation: there is a largest value among the two explicit
configuration families, and every odd non-nilpotent group with smallest prime
factor `q` and `q²` dividing its order has `psiRatio` at most that value.

This is only the statement of a conjecture supported by the restricted
calculation; it is not a theorem and is not used by the proved `q = 3`
development. -/
def GeneralQConjecture (q : ℕ) : Prop :=
  ∃ M : ℚ, IsGeneralQConfigurationMaximum q M ∧
    ∀ (G : Type u) [Group G] [Fintype G], GeneralQScope q G → psiRatio G ≤ M

end PsiQ2
