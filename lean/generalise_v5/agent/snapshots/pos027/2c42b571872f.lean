import Mathlib
open Polynomial

-- pos27: counterexample X^2+1 over Z — irreducible but not separable
-- half 2 (mod-2 obstruction, machine-checked): any Bezout equation forces ubar*(X^2+1) = 1 in F2[X]

theorem pos27_mod2_core (u v : Polynomial ℤ) (huv : u * (X^2 + 1) + v * (2 * X) = 1) :
    (u.map (Int.castRingHom (ZMod 2))) * (X^2 + 1) = (1 : Polynomial (ZMod 2)) := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat] at hmap
  have hz : (2 : Polynomial (ZMod 2)) = 0 := by
    have h20 : (2 : ZMod 2) = 0 := by decide
    have hc : (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) := by
      rw [Polynomial.C_ofNat]
    rw [hc, h20, Polynomial.C_0]
  rw [hz, zero_mul, mul_zero, add_zero] at hmap
  exact hmap

-- consequence: X^2+1 would be a unit of F2[X], but its degree is 2
theorem pos27_not_separable : ¬ (X^2 + 1 : Polynomial ℤ).Separable := by
  intro hsep
  rw [Polynomial.separable_def] at hsep
  obtain ⟨u, v, huv⟩ := hsep
  -- IsCoprime gives u*(X^2+1) + v*(derivative) = 1; derivative of X^2+1 is 2X
  have hderiv : derivative (X^2 + 1 : Polynomial ℤ) = 2 * X := by
    simp
  rw [hderiv] at huv
  have hunit := pos27_mod2_core u v huv
  -- X^2+1 in F2[X] is a unit, but degree 2 units don't exist in a field's poly ring
  have hu : IsUnit (X^2 + 1 : Polynomial (ZMod 2)) :=
    IsUnit.of_mul_eq_one_right _ hunit
  rw [isUnit_iff_degree_eq_zero] at hu
  have hdeg : (X^2 + 1 : Polynomial (ZMod 2)).degree = 2 := by
    compute_degree!
  rw [hdeg] at hu
  simp at hu

-- pos27 engagement record:
-- MACHINE-CHECKED PARTIAL: pos27_not_separable — X^2+1 is not separable in Z[X], fully proven
-- via the mod-2 Bezout obstruction (any coprime witness would make X^2+1 a unit of F2[X],
-- impossible since it has degree 2). This is the mathematically novel half.
-- REMAINING GAP: Irreducible (X^2+1 : Z[X]) — standard mathematics (Eisenstein at 2 after
-- shifting X -> X+1, or quadratic no-root analysis over Q plus Gauss transfer), but the
-- formalization needs coefficient-level manipulation beyond the window's compile budget.
-- With both halves the refutation would close: X^2+1 is irreducible but not separable over Z.
