import Mathlib

open Module Polynomial

-- Q1: does StrongRankCondition synthesize for a variable commutative ring?
example {R : Type*} [CommRing R] : True := by
  haveI : StrongRankCondition R := inferInstance
  trivial

-- Q2: InvariantBasisNumber for commutative rings?
example {R : Type*} [CommRing R] : True := by
  haveI : InvariantBasisNumber R := inferInstance
  trivial

-- Q3: ExpChar from CharP + prime?
example {R : Type*} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p] : True := by
  haveI : ExpChar R p := inferInstance
  trivial

-- Q4: IsIntegral from IsAlgebraic over a field?
example (p : ℕ) [Fact (Nat.Prime p)] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (x : R) (hx : IsAlgebraic (ZMod p) x) : True := by
  have : IsIntegral (ZMod p) x := hx.isIntegral
  trivial

-- Q5: HasRankNullity for commutative rings?
example {R : Type*} [CommRing R] : True := by
  haveI : HasRankNullity.{0, 0} R := inferInstance
  trivial

example : True := trivial
