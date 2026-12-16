import Mathlib

-- probe: quotient ring idioms
example {R : Type*} [Ring R] (I : Ideal R) : Type := R ⧸ I
example {R : Type*} [Ring R] (I : Ideal R) : R →+* (R ⧸ I) := Ideal.Quotient.mk I
example {R : Type*} [Ring R] (I : Ideal R) : Prop := Function.Surjective (Ideal.Quotient.mk I)
