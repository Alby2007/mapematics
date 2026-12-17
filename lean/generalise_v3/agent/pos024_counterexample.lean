import Mathlib

-- pos 24 refutation: the weakened statement claims every finite commutative ring of
-- characteristic p has prime-power cardinality WITH p prime. K = ZMod 4, p = 4 is a
-- counterexample: CharP (ZMod 4) 4 holds, but 4 is not prime.
theorem pos024_counterexample :
    ¬∃ n : ℕ, Nat.Prime 4 ∧ Fintype.card (ZMod 4) = 4 ^ n := by
  rintro ⟨n, hp, -⟩
  exact (by decide : ¬Nat.Prime 4) hp

-- faithfulness: the witness actually satisfies the hypotheses of the weakened statement
example : CharP (ZMod 4) 4 := inferInstance
example : Fintype.card (ZMod 4) = 4 := by decide
example : CommRing (ZMod 4) := inferInstance
