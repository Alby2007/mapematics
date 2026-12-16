import Mathlib

-- @@const_div_involutive._simp_2|tc-commgroup-to-group
example : ∀ {G : Type*} [inst : Group G] (a : G), (Function.Involutive fun x => a / x) = True := by exact?
