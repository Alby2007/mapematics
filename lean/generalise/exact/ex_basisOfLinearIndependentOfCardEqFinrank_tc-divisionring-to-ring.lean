import Mathlib

-- @@basisOfLinearIndependentOfCardEqFinrank|tc-divisionring-to-ring
example : {K : Type*} →
  {V : Type v} →
    [inst : Ring K] →
      [inst_1 : AddCommGroup V] →
        [inst_2 : _root_.Module K V] →
          {ι : Type*} →
            [inst_3 : Fintype ι] →
              [Nonempty ι] →
                {b : ι → V} → LinearIndependent K b → Fintype.card ι = Module.finrank K V → Module.Basis ι K V := by exact?
