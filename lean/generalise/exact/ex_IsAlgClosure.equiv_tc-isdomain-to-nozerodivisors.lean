import Mathlib

-- @@IsAlgClosure.equiv|tc-isdomain-to-nozerodivisors
example : (R : Type*) →
  [inst : CommRing R] →
    [NoZeroDivisors R] →
      (L : Type v) →
        (M : Type w) →
          [inst_2 : Field L] →
            [inst_3 : Field M] →
              [inst_4 : Algebra R M] →
                [inst_5 : Module.IsTorsionFree R M] →
                  [IsAlgClosure R M] →
                    [inst_7 : Algebra R L] → [inst_8 : Module.IsTorsionFree R L] → [IsAlgClosure R L] → L ≃ₐ[R] M := by exact?
