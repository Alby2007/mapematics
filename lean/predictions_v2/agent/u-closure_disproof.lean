import Mathlib

-- Counterexample to u-closure-induction: in the multiplicative monoid of ZMod 2,
-- s = {0} has closure {0, 1}. The motive `motive x y := (x = 0 → y = 0)` satisfies
-- all four induction hypotheses but fails at x = 0, y = 1.
theorem closure_induction_counterexample :
    ∃ (M : Type) (_ : Monoid M) (s : Set M) (motive : M → M → Prop),
      (∀ x ∈ s, ∀ y ∈ s, motive x y) ∧
      (∀ y, motive 1 y) ∧
      (∀ x y z, motive x z → motive y z → motive (x * y) z) ∧
      ∃ (x y : M) (_ : x ∈ Submonoid.closure s) (_ : y ∈ Submonoid.closure s),
        ¬ motive x y := by
  refine ⟨ZMod 2, inferInstance, {0}, (fun x y => (x = 0 → y = 0)), ?_, ?_, ?_, ?_⟩
  · -- x y in {0}: both are 0, motive 0 0 is trivially true
    rintro x rfl y rfl
    exact fun h => h
  · -- motive 1 y: 1 ≠ 0 in ZMod 2 so the implication is vacuous
    intro y h
    exact absurd h one_ne_zero
  · -- motive x z ∧ motive y z → motive (x*y) z
    intro x y z hxz hyz hxy
    -- need z = 0 given x*y = 0; in ZMod 2, a product is 0 iff a factor is 0
    -- (x*y) = 0 means x = 0 or y = 0 (ZMod 2 is a field)
    have : x = 0 ∨ y = 0 := by
      by_contra hcon
      push_neg at hcon
      have : x * y ≠ 0 := mul_ne_zero hcon.1 hcon.2
      exact this hxy
    rcases this with rfl | rfl
    · exact hxz rfl
    · exact hyz rfl
  · -- x = 0, y = 1 are both in the closure of {0}, but motive 0 1 fails
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · exact Submonoid.subset_closure rfl
    · -- 1 is in every submonoid
      exact Submonoid.one_mem _
    · exact fun h => one_ne_zero (h rfl)
