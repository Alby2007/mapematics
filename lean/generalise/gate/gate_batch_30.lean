import Mathlib

-- @@minpoly.instAlgebraSubtypeMemSubringSubalgebraIntegralClosure|tc-field-to-divisionring
example : {K : Type*} →
    {L : Type*} →
      [inst : DivisionRing K] →
        [inst_1 : Field L] → [inst_2 : Algebra K L] → (A : Subring K) → Algebra ↥A ↥(integralClosure (↥A) L) := by sorry
