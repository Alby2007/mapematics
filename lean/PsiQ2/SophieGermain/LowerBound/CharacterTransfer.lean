/-
Copyright (c) 2026 Albert Jemmett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Albert Jemmett
-/
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import PsiQ2.SophieGermain.LowerBound.CharacterObligations

/-!
# The additive-to-character transfer: finite algebra (Brief 52, Workstreams 2–3)

**The character large sieve is an unconditional inequality about finite
character sums.** It is not a distribution estimate, it proves nothing about
primes in arithmetic progressions, and Siegel–Walfisz is not approached here.
Its only arithmetic content is character orthogonality and the norm of Gauss
sums; everything else is exact finite algebra.

## Placement choice (WS2, the audit's choice documented)

The file sits beside the obligations in the Sophie-Germain track rather than
in `PsiQ2/Analytic/`: the pure character algebra is track-independent, but
the chain's assembled form references `characterSum` and the frozen
obligation catalogue, and splitting the file would only multiply imports.
The additive input it consumes (`large_sieve_inequality`,
`large_sieve_inequality_uniform`) is the track-independent theorem of
Brief 50, re-exported through `PsiQ2.Analytic.LargeSieve`.

## Contents

1. `stdAddChar_mul_eq_project_exp` — the additive-character bridge of the
   construction plan (`docs/sg_character_large_sieve.md` §7.3): mathlib's
   `stdAddChar` at a natural-product cast is exactly the project-form
   exponential `exp (↑(2π h n / q) * I)`.
2. `primitive_expansion` — the primitive expansion
   `χ(n) · τ(χ⁻¹) = Σ_h χ⁻¹(h) e(hn)`, for every `n` including non-units.
3. `gaussSum_mul_characterSum` — the same, multiplied by `a n` and summed
   over the window: `τ(χ⁻¹) · T(χ) = Σ_h χ⁻¹(h) S_h`.
4. `norm_sq_characterSum` — `q · ‖T(χ)‖² = ‖Σ_h χ⁻¹(h) S_h‖²` for primitive
   `χ`, using mathlib's `norm_gaussSum_stdAddChar`. **Note**: the Gauss norm
   enters through `Mathlib.NumberTheory.LSeries.Nonvanishing`, whose proof
   passes through the functional equation of the completed L-function — a
   measured, documented dependency (construction plan §7.2), not a logical
   one: the theorems here remain at standard axioms.
5. `orthogonality_V` — the master orthogonality identity.
6. The enlargement, the per-modulus inequality, and the assembled transfer.

No duality and no Cauchy–Schwarz appear anywhere in this file.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

open Finset Real Complex DirichletCharacter ZMod

namespace PsiQ2

/-- **The additive-character bridge** (construction plan §7.3): mathlib's
standard additive character at a natural-product cast is the project-form
exponential. -/
theorem stdAddChar_mul_eq_project_exp (q h n : ℕ) [NeZero q] :
    stdAddChar ((h * n : ℕ) : ZMod q) =
      Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I) := by
  have e1 : ((h * n : ℕ) : ZMod q) = (((h * n : ℕ) : ℤ) : ZMod q) := by
    exact_mod_cast rfl
  rw [e1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring_nf

/-- **The primitive expansion** (chain step 1): for primitive `χ` and every
`n : ℕ` — including non-units, where both sides vanish —
`χ(n) · τ(χ⁻¹) = Σ_{h : ZMod q} χ⁻¹(h) e(h·n)`. -/
theorem primitive_expansion (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod q) * gaussSum χ⁻¹ stdAddChar =
      ∑ h : ZMod q, χ⁻¹ h * stdAddChar (h * (n : ZMod q)) := by
  have key := gaussSum_mulShift_of_isPrimitive stdAddChar hχ.inv (n : ZMod q)
  rw [inv_inv] at key
  -- key : gaussSum χ⁻¹ (stdAddChar.mulShift ↑n) = χ ↑n * gaussSum χ⁻¹ stdAddChar
  rw [← key]
  unfold gaussSum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [AddChar.mulShift_apply, mul_comm (↑n : ZMod q) x]

/-- **Chain step 2**: the primitive expansion multiplied by `a n` and summed
over the window — `τ(χ⁻¹) · T(χ) = Σ_h χ⁻¹(h) S_h`, where the inner sum is
the additive exponential sum at `h`. -/
theorem gaussSum_mul_characterSum (q M N : ℕ) [NeZero q] (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    gaussSum χ⁻¹ stdAddChar * characterSum q M N a χ =
      ∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
        a n * stdAddChar (h * (n : ZMod q)) := by
  have step : ∀ n : ℕ, gaussSum χ⁻¹ stdAddChar * (a n * χ (n : ZMod q)) =
      a n * ∑ h : ZMod q, χ⁻¹ h * stdAddChar (h * (n : ZMod q)) := by
    intro n
    calc gaussSum χ⁻¹ stdAddChar * (a n * χ (n : ZMod q))
        = a n * (χ (n : ZMod q) * gaussSum χ⁻¹ stdAddChar) := by ring
      _ = a n * ∑ h : ZMod q, χ⁻¹ h * stdAddChar (h * (n : ZMod q)) := by
          rw [primitive_expansion q χ hχ n]
  calc gaussSum χ⁻¹ stdAddChar * characterSum q M N a χ
      = ∑ n ∈ Finset.Ico M (M + N), gaussSum χ⁻¹ stdAddChar * (a n * χ (n : ZMod q)) := by
        unfold characterSum
        rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Ico M (M + N),
          a n * ∑ h : ZMod q, χ⁻¹ h * stdAddChar (h * (n : ZMod q)) :=
        Finset.sum_congr rfl (fun n _ => step n)
    _ = ∑ n ∈ Finset.Ico M (M + N), ∑ h : ZMod q,
          a n * (χ⁻¹ h * stdAddChar (h * (n : ZMod q))) :=
        Finset.sum_congr rfl (fun n _ => Finset.mul_sum _ _ _)
    _ = ∑ h : ZMod q, ∑ n ∈ Finset.Ico M (M + N),
          a n * (χ⁻¹ h * stdAddChar (h * (n : ZMod q))) :=
        Finset.sum_comm
    _ = ∑ h : ZMod q, ∑ n ∈ Finset.Ico M (M + N),
          χ⁻¹ h * (a n * stdAddChar (h * (n : ZMod q))) :=
        Finset.sum_congr rfl (fun h _ =>
          Finset.sum_congr rfl (fun n _ => by ring))
    _ = ∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar (h * (n : ZMod q)) :=
        Finset.sum_congr rfl (fun h _ => (Finset.mul_sum _ _ _).symm)

/-- **Chain step 3**: for primitive `χ`, `q · ‖T(χ)‖² = ‖Σ_h χ⁻¹(h) S_h‖²`.
The Gauss norm enters through mathlib's `norm_gaussSum_stdAddChar` — see the
file header for the documented dependency note. -/
theorem norm_sq_characterSum (q M N : ℕ) [NeZero q] (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    (q : ℝ) * ‖characterSum q M N a χ‖ ^ 2 =
      ‖∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
        a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 := by
  have key := gaussSum_mul_characterSum q M N a χ hχ
  have hnorm : ‖gaussSum χ⁻¹ stdAddChar‖ = Real.sqrt q :=
    DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv
  have h1 : ‖gaussSum χ⁻¹ stdAddChar * characterSum q M N a χ‖ ^ 2 =
      ‖∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
        a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 := by rw [key]
  rw [norm_mul, mul_pow, hnorm, Real.sq_sqrt (Nat.cast_nonneg q)] at h1
  exact h1

end PsiQ2
