import Mathlib
set_option maxErrors 1000000
open Polynomial
open scoped Quaternion

-- TAG: TIER1-EXACT
example : ∀ {R : Type u_1} {S : Type u_2} [inst : CommRing R] [(nilradical R).IsPrime] [inst_2 : CommRing S] [NoZeroDivisors S]
  (φ : R →+* S) (f : Polynomial R), f.Monic → Irreducible (Polynomial.map φ f) → Irreducible f := by
  exact?

-- TAG: TIER1-AESOP
example : ∀ {R : Type u_1} {S : Type u_2} [inst : CommRing R] [(nilradical R).IsPrime] [inst_2 : CommRing S] [NoZeroDivisors S]
  (φ : R →+* S) (f : Polynomial R), f.Monic → Irreducible (Polynomial.map φ f) → Irreducible f := by
  aesop
