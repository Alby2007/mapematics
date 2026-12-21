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

/-- The inverse character at a **unit** agrees with the character of the ring
inverse — the bridge mathlib's `inv_apply'` cannot give here, since it requires
the *domain* to be a group with zero. Proved from multiplicativity and
`ZMod.mul_inv_of_unit`. -/
theorem inv_char_apply_of_isUnit (q : ℕ) (χ : DirichletCharacter ℂ q) {h : ZMod q}
    (hh : IsUnit h) : χ⁻¹ h = χ h⁻¹ := by
  rw [MulChar.inv_apply_eq_inv']
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ZMod.inv_mul_of_unit h hh]
  exact map_one χ

/-- **The inner character sum, unified** (chain step 4, inner collapse): for
any `h h' : ZMod q`, the sum over all characters of `χ⁻¹(h) χ(h')` is `φ(q)`
when `h = h'` is a unit and `0` otherwise — non-unit rows vanish termwise,
and the unit case is mathlib's `sum_char_inv_mul_char_eq` verbatim. -/
theorem inner_char_sum (q : ℕ) [NeZero q] (h h' : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ h * χ h' =
      if h = h' ∧ IsUnit h then (q.totient : ℂ) else 0 := by
  by_cases hu : IsUnit h
  · have key := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu h'
    have hsame : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ h * χ h' =
        ∑ χ : DirichletCharacter ℂ q, χ h⁻¹ * χ h' :=
      Finset.sum_congr rfl (fun χ _ => by rw [inv_char_apply_of_isUnit q χ hu])
    rw [hsame, key]
    by_cases he : h = h'
    · rw [ite_eq_left he, ite_eq_left ⟨he, hu⟩]
    · rw [ite_eq_right he, ite_eq_right (fun ⟨e, _⟩ => he e)]
  · rw [ite_eq_right (fun ⟨_, u⟩ => hu u)]
    refine Finset.sum_eq_zero (fun χ _ => ?_)
    rw [MulChar.map_nonunit _ hu, zero_mul]

/-- **The master orthogonality identity, complexified** (chain step 4): the
sum over all characters mod `q` of `‖V(χ)‖²`, where
`V(χ) = Σ_h χ⁻¹(h) S_h`, is `φ(q)` times the sum of `‖S_h‖²` over units —
here in `ℂ`, with `star` playing the conjugate role throughout. No step is
gestured at: product expansion (`Finset.sum_mul_sum`), the conjugation
rewrite (`MulChar.star_apply'` at `χ⁻¹`, for *all* `h'` including non-units),
the commutation, the inner collapse (`inner_char_sum`), and the filter. -/
theorem orthogonality_V_complex (q : ℕ) [NeZero q] (S : ZMod q → ℂ) :
    ((∑ χ : DirichletCharacter ℂ q,
        ‖∑ h : ZMod q, χ⁻¹ h * S h‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) *
        ∑ h ∈ Finset.univ.filter (fun h => IsUnit h), star (S h) * S h := by
  classical
  -- abbreviations
  set V : DirichletCharacter ℂ q → ℂ := fun χ => ∑ h : ZMod q, χ⁻¹ h * S h with hV
  -- step A: the cast real sum is the sum of star·self products
  have hA : ((∑ χ : DirichletCharacter ℂ q, ‖V χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, star (V χ) * V χ := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [Complex.ofReal_pow, RCLike.star_def]
    exact (Complex.conj_mul' (V χ)).symm
  -- step B: expand the star of the sum pointwise
  have hB : ∀ χ : DirichletCharacter ℂ q, star (V χ) =
      ∑ h' : ZMod q, χ h' * star (S h') := by
    intro χ
    simp only [hV]
    rw [star_sum]
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    have hstar : star ((χ⁻¹) h') = χ h' := by
      have := MulChar.star_apply' (χ⁻¹ : DirichletCharacter ℂ q) h'
      rwa [inv_inv] at this
    rw [star_mul, hstar]
    ring
  -- the main computation in ℂ
  have hC : ∑ χ : DirichletCharacter ℂ q, star (V χ) * V χ =
      (q.totient : ℂ) *
        ∑ h ∈ Finset.univ.filter (fun h => IsUnit h), star (S h) * S h := by
    calc ∑ χ : DirichletCharacter ℂ q, star (V χ) * V χ
        = ∑ χ : DirichletCharacter ℂ q,
            (∑ h' : ZMod q, χ h' * star (S h')) * (∑ h : ZMod q, χ⁻¹ h * S h) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [hB χ]
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ h' : ZMod q, ∑ h : ZMod q,
            (χ h' * star (S h')) * ((χ⁻¹) h * S h) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [Finset.sum_mul_sum]
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ h' : ZMod q, ∑ h : ZMod q,
            star (S h') * S h * ((χ⁻¹) h * χ h') := by
          refine Finset.sum_congr rfl (fun χ _ =>
            Finset.sum_congr rfl (fun h' _ =>
              Finset.sum_congr rfl (fun h _ => by ring)))
      _ = ∑ h' : ZMod q, ∑ h : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            star (S h') * S h * ((χ⁻¹) h * χ h') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun h' _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ h' : ZMod q, ∑ h : ZMod q,
            star (S h') * S h * ∑ χ : DirichletCharacter ℂ q, (χ⁻¹) h * χ h' := by
          refine Finset.sum_congr rfl (fun h' _ =>
            Finset.sum_congr rfl (fun h _ => ?_))
          rw [← Finset.mul_sum]
      _ = ∑ h' : ZMod q, ∑ h : ZMod q,
            star (S h') * S h *
              (if h = h' ∧ IsUnit h then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun h' _ =>
            Finset.sum_congr rfl (fun h _ => ?_))
          rw [inner_char_sum q h h']
      _ = ∑ h' : ZMod q, star (S h') * S h' *
            (if IsUnit h' then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun h' _ => ?_)
          rw [Finset.sum_eq_single h' _ _]
          · by_cases hu : IsUnit h'
            · rw [ite_eq_left ⟨rfl, hu⟩, ite_eq_left hu]
            · rw [ite_eq_right (fun e => hu e.2), ite_eq_right hu, mul_zero]
          · intro x _ hxne
            rw [ite_eq_right (fun e => hxne e.1), mul_zero]
          · simp
      _ = ∑ h' ∈ Finset.univ.filter (fun h => IsUnit h),
            star (S h') * S h' * (q.totient : ℂ) := by
          have hmul : ∀ h' : ZMod q,
              star (S h') * S h' * (if IsUnit h' then (q.totient : ℂ) else 0) =
                if IsUnit h' then star (S h') * S h' * (q.totient : ℂ) else 0 := by
            intro h'
            by_cases hu : IsUnit h'
            · rw [ite_eq_left hu, ite_eq_left hu]
            · rw [ite_eq_right hu, ite_eq_right hu, mul_zero]
          rw [Finset.sum_congr rfl (fun h' _ => hmul h')]
          rw [Finset.sum_filter]
      _ = (q.totient : ℂ) *
            ∑ h' ∈ Finset.univ.filter (fun h => IsUnit h), star (S h') * S h' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h' _ => ?_)
          ring
  -- assemble
  rw [hA, hC]

/-- **The master orthogonality identity** (chain step 4), real-valued:
`Σ_{χ mod q} ‖V(χ)‖² = φ(q) Σ_{h unit} ‖S_h‖²`. Extracted from the
complexified version by `Complex.ofReal` injectivity; the conjugate products
are the squared norms by `Complex.conj_mul'` termwise. -/
theorem orthogonality_V (q : ℕ) [NeZero q] (S : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ h : ZMod q, χ⁻¹ h * S h‖ ^ 2 =
      (q.totient : ℝ) *
        ∑ h ∈ Finset.univ.filter (fun h => IsUnit h), ‖S h‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [orthogonality_V_complex q S]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [RCLike.star_def]
  exact Complex.conj_mul' (S h)

/-- **Chain steps 5–6, the per-modulus inequality** — in exactly the form that
sums: the primitive-character sum at modulus `q`, weighted by `q/φ(q)`, is at
most the Farey sum over coprime `h < q` at the project-form exponentials.
The right side is the additive large sieve's inner sum verbatim; the
reindexing from `ZMod q` units to coprime naturals is `Finset.sum_bij` with
`ZMod.val`. -/
theorem per_modulus_inequality (q M N : ℕ) [NeZero q] (a : ℕ → ℂ) :
    ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖characterSum q M N a χ‖ ^ 2
      ≤ ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2 := by
  classical
  -- the S function of the orthogonality identity, in stdAddChar form
  set S : ZMod q → ℂ := fun x => ∑ n ∈ Finset.Ico M (M + N),
    a n * stdAddChar (x * (n : ZMod q)) with hS
  -- step A: q · Σ* ‖T‖² = Σ* ‖V‖² pointwise (norm_sq_characterSum)
  have hA : (q : ℝ) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive), ‖characterSum q M N a χ‖ ^ 2
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ hχ => ?_)
    exact norm_sq_characterSum q M N a χ (Finset.mem_filter.mp hχ).2
  -- step B: enlargement — primitive ⊆ all, termwise nonnegative
  have hB : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive),
        ‖∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar (h * (n : ZMod q))‖ ^ 2
      ≤ ∑ χ : DirichletCharacter ℂ q,
        ‖∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun χ _ _ => sq_nonneg _)
  -- step C: orthogonality
  have hC : ∑ χ : DirichletCharacter ℂ q,
        ‖∑ h : ZMod q, χ⁻¹ h * ∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar (h * (n : ZMod q))‖ ^ 2
      = (q.totient : ℝ) * ∑ h ∈ Finset.univ.filter (fun h : ZMod q => IsUnit h),
        ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 :=
    orthogonality_V q S
  -- assemble: q · Σ* ‖T‖² ≤ φ · Σ_unit ‖S‖²
  have hTotPos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hMain : (q : ℝ) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive), ‖characterSum q M N a χ‖ ^ 2
      ≤ (q.totient : ℝ) * ∑ h ∈ Finset.univ.filter (fun h : ZMod q => IsUnit h),
        ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 := by
    rw [hA]; exact le_trans hB (le_of_eq hC)
  -- divide by φ(q) > 0
  have hDiv : ((q : ℝ) / q.totient) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive), ‖characterSum q M N a χ‖ ^ 2
      ≤ ∑ h ∈ Finset.univ.filter (fun h : ZMod q => IsUnit h),
        ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar (h * (n : ZMod q))‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hTotPos]
    rw [show (∑ h ∈ Finset.univ.filter (fun h : ZMod q => IsUnit h),
          ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar (h * (n : ZMod q))‖ ^ 2) *
        (q.totient : ℝ) = (q.totient : ℝ) * (∑ h ∈ Finset.univ.filter
          (fun h : ZMod q => IsUnit h),
          ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar (h * (n : ZMod q))‖ ^ 2) from
      mul_comm _ _]
    exact hMain
  -- step D: reindex the unit sum to coprime naturals in range q
  have hReindex : ∑ h ∈ Finset.univ.filter (fun h : ZMod q => IsUnit h),
        ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar (h * (n : ZMod q))‖ ^ 2
      = ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar ((h : ZMod q) * (n : ZMod q))‖ ^ 2 := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, ?_⟩
      have e : ((x.val : ℕ) : ZMod q) = x := by
        rw [ZMod.natCast_zmod_val]
      rw [← ZMod.isUnit_iff_coprime x.val q]
      rwa [e]
    · intro x₁ _ x₂ _ hh
      exact ZMod.val_injective q hh
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_range] at hh
      refine ⟨(h : ZMod q), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.isUnit_iff_coprime h q]
        exact hh.2
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh.1]
    · intro x _
      have e : ((x.val : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val x
      rw [e]
  -- step E: the exponential bridge, pointwise in h n
  have hBridge : ∀ h : ℕ, h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q) →
      ‖∑ n ∈ Finset.Ico M (M + N), a n * stdAddChar ((h : ZMod q) * (n : ZMod q))‖ ^ 2
        = ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2 := by
    intro h hh
    have esum : (∑ n ∈ Finset.Ico M (M + N),
          a n * stdAddChar ((h : ZMod q) * (n : ZMod q)))
        = ∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have ecast : ((h : ZMod q) * (n : ZMod q)) = ((h * n : ℕ) : ZMod q) := by
        push_cast
        rfl
      rw [ecast, stdAddChar_mul_eq_project_exp q h n]
    rw [esum]
  rw [hReindex] at hDiv
  rw [Finset.sum_congr rfl hBridge] at hDiv
  exact hDiv

/-- **The summation core, with the additive hypothesis abstract** — the only
step of the whole transfer at which any additive large sieve input enters.
Everything before it is exact finite algebra; this is what makes the transfer
visibly independent of Brief 50's specific proof. -/
theorem characterLargeSieve_of_additive_uniform :
    largeSieveUniform_obligation → characterLargeSieve_obligation := by
  intro hadd N Q M hN hQ a hsupp
  have hsum : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖characterSum q M N a χ‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2 := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    exact per_modulus_inequality q M N a
  exact le_trans hsum (hadd N Q M hN hQ a hsupp)

/-- **WS3 item 3: the additive-to-character transfer is a theorem.** Proved
through `characterLargeSieve_of_additive_uniform`, so the implication is
visibly independent of *how* the additive input is proved. -/
theorem additiveToCharacterTransfer_holds : additiveToCharacterTransfer_obligation :=
  characterLargeSieve_of_additive_uniform

/-- **WS3 item 2: the character large sieve is a theorem** — unconditional, at
the uniform constant `πN + Q²`. **This is an inequality about finite character
sums**: not a distribution estimate, nothing about primes in arithmetic
progressions, Siegel–Walfisz untouched. -/
theorem characterLargeSieve_holds : characterLargeSieve_obligation :=
  additiveToCharacterTransfer_holds largeSieveUniform_holds

/-- **WS3 item 4: the primary-constant form** — the character large sieve at
the sharper additive constant `Q² + 2π⌊N/2⌋`. The transfer is lossless: the
constant passes verbatim. Same honesty frame as `characterLargeSieve_holds`. -/
theorem characterLargeSieve_primary (N Q M : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (a : ℕ → ℂ)
    (hsupp : ∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖characterSum q M N a χ‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  have hsum : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ‖characterSum q M N a χ‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2 := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    exact per_modulus_inequality q M N a
  exact le_trans hsum (large_sieve_inequality N Q M hN hQ a hsupp)

end PsiQ2
