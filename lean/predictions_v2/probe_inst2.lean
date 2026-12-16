import Mathlib

open Module Polynomial

-- Q1: with Nontrivial?
example {R : Type*} [CommRing R] [Nontrivial R] : True := by
  haveI : StrongRankCondition R := inferInstance
  trivial

-- Q2: InvariantBasisNumber with Nontrivial?
example {R : Type*} [CommRing R] [Nontrivial R] : True := by
  haveI : InvariantBasisNumber R := inferInstance
  trivial

-- Q3: search for the instance names
#check (inferInstance : StrongRankCondition ℤ)
#check (inferInstance : InvariantBasisNumber ℤ)
#synth StrongRankCondition (ZMod 5)

-- Q4: HasRankNullity with correct universes
example {R : Type} [CommRing R] : True := by
  haveI : HasRankNullity R := inferInstance
  trivial

example : True := trivial
