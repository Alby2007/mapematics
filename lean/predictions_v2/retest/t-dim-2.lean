import Mathlib

theorem tower_law_rings {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Free R S] [Module.Free S T] [Module.Finite R S] [Module.Finite S T] :
    Module.finrank R T = Module.finrank S T * Module.finrank R S := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- trivial base ring: finrank over a subsingleton semiring is 1
    haveI := hR
    have h1S : (1 : S) = 0 := by
      have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
      calc (1 : S) = algebraMap R S 1 := (map_one _).symm
        _ = algebraMap R S 0 := by rw [h10]
        _ = 0 := map_zero _
    haveI : Subsingleton S := ⟨fun x y => by
      have hx : x = 1 * x := (one_mul x).symm
      have hy : y = 1 * y := (one_mul y).symm
      rw [hx, h1S, zero_mul, hy, h1S, zero_mul]⟩
    have eRT : Module.finrank R T = 1 := Module.finrank_subsingleton
    have eRS : Module.finrank R S = 1 := Module.finrank_subsingleton
    have eST : Module.finrank S T = 1 := Module.finrank_subsingleton
    rw [eRT, eRS, eST]
  · rcases subsingleton_or_nontrivial S with hS | hS
    · -- middle ring trivial: T trivial too; base-ring finranks 0, middle finrank 1
      haveI := hS
      have h1T : (1 : T) = 0 := by
        have h10 : (1 : S) = 0 := Subsingleton.elim 1 0
        calc (1 : T) = algebraMap S T 1 := (map_one _).symm
          _ = algebraMap S T 0 := by rw [h10]
          _ = 0 := map_zero _
      haveI : Subsingleton T := ⟨fun x y => by
        have hx : x = 1 * x := (one_mul x).symm
        have hy : y = 1 * y := (one_mul y).symm
        rw [hx, h1T, zero_mul, hy, h1T, zero_mul]⟩
      have hT0 : Module.finrank R T = 0 := Module.finrank_zero_of_subsingleton
      have hS0 : Module.finrank R S = 0 := Module.finrank_zero_of_subsingleton
      have eST : Module.finrank S T = 1 := Module.finrank_subsingleton
      rw [hT0, hS0, eST, mul_zero]
    · -- both nontrivial: strong rank condition synthesizes, library tower law applies
      rw [mul_comm]
      exact (Module.finrank_mul_finrank R S T).symm
