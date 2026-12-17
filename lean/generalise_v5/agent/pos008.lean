import Mathlib
open Ideal

-- pos8 engagement record:
-- FORWARD direction: isMaximal_of_irreducible already needs only [CommSemiring R] [IsPrincipalIdealRing R]
--   — no domain hypothesis at all. Proven at weakened generality by direct application.
-- REVERSE direction: irreducible_of_isMaximal_span_singleton needs [IsDomain α] via span_singleton_prime.
--   Recovery of IsDomain from NoZeroDivisors+Nontrivial FAILS for semirings: IsDomain extends
--   IsCancelMulZero, and multiplicative cancellation does NOT follow from no-zero-divisors without
--   subtraction (needs a*(x-y)=0 argument). Whether PIR+NoZeroDivisors semirings are automatically
--   cancellative is a genuine open question — neither proof nor counterexample found in-window.

-- forward direction at full weakened generality, machine-checked:
theorem pos8_forward {R : Type u} [CommSemiring R] [IsPrincipalIdealRing R] [NoZeroDivisors R] {p : R}
    (hp : p ≠ 0) (h : Irreducible p) : Ideal.IsMaximal (R ∙ p) :=
  PrincipalIdealRing.isMaximal_of_irreducible h
