import Mathlib

-- @@Submodule.inductionOnRank|tc-isdomain-to-nozerodivisors
example : {ι : Type w} →
  {R : Type*} →
    {M : Type*} →
      [inst : Ring R] →
        [StrongRankCondition R] →
          [inst_2 : AddCommGroup M] →
            [inst_3 : _root_.Module R M] →
              [NoZeroDivisors R] →
                [Finite ι] →
                  Module.Basis ι R M →
                    (P : Submodule R M → Sort u_2) →
                      ((N : Submodule R M) →
                          ((N' : Submodule R M) →
                              N' ≤ N → (x : M) → x ∈ N → (∀ (c : R), ∀ y ∈ N', c • x + y = 0 → c = 0) → P N') →
                            P N) →
                        (N : Submodule R M) → P N := by exact?
