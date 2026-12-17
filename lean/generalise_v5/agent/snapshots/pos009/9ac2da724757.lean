import Mathlib
open Polynomial

-- pos9: injective phi : R -> S, S NoZeroDivisors.
-- trivial R: no irreducibles in trivial S, hypothesis impossible (vacuous).
-- nontrivial R: S nontrivial too (injectivity), R inherits cancellation through the embedding.

theorem pos9_proof : ∀ {R : Type u_1} [inst : CommRing R] {S : Type u_2} [inst_1 : CommRing S]
    [NoZeroDivisors S] {φ : R →+* S},
    Function.Injective ⇑φ → ∀ {f : Polynomial R}, f.IsPrimitive → Irreducible (Polynomial.map φ f) → Irreducible f := by
  intro R _ S _ hnzdS φ hinj f hprim hirr
  rcases subsingleton_or_nontrivial R with hs | hn
  · exfalso
    -- S is trivial as well: φ injective forces 1 = 0 in S whenever 1 = 0 in R
    have hS : Subsingleton S := ⟨fun x y => by
      have h10R : (1 : R) = 0 := Subsingleton.elim 1 0
      have : φ 1 = φ 0 := by rw [h10R]
      rw [map_one, map_zero] at this
      have h10S : (1 : S) = 0 := this
      have hx : x = 1 * x := (one_mul x).symm
      have hy : y = 1 * y := (one_mul y).symm
      rw [hx, hy, h10S, zero_mul, zero_mul]⟩
    haveI := hS
    exact hirr.not_isUnit (isUnit_of_subsingleton _)
  · sorry
