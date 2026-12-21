/-
Copyright (c) 2026 Albert Jemmett-Waite. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Albert Jemmett-Waite, Devin
-/
import PsiQ2.SophieGermain.LowerBound.ConductorReorganization
import PsiQ2.SophieGermain.LowerBound.CharacterTransfer

/-!
# The coprime reduction (Brief 53, Workstream 2)

Unconditional finite algebra reducing the coprime-variance large sieve to
primitive character sums, per the audit `docs/sg_character_large_sieve.md` §9:

1. **The variance identity**: for each modulus `q`, the sum over coprime
   residue classes of the squared deviation from the coprime mean equals
   `(1/φ(q))` times the sum over non-principal characters of `‖S(χ)‖²` —
   exact, no inequality.
2. **The Möbius coprimality expansion**: `1[(n,q)=1] = Σ_{e∣(n,q)} μ(e)`,
   the divisor-sum detector kernel.
3. **The imprimitive expansion**: for `χ` mod `q` induced by primitive `χ*`
   mod `d`, `S(χ) = Σ_{e∣q} μ(e) χ*(e) Tₑ(χ*)` where `Tₑ` is the diluted
   character sum.

**Nothing here is a distribution estimate**; everything is exact finite
algebra about finite sums with arbitrary complex coefficients.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

open Finset DirichletCharacter ZMod ArithmeticFunction Complex

namespace PsiQ2

section MoebiusKernel

/-- **The divisor-sum Möbius detector** (integer form):
`Σ_{d∣m} μ(d) = 1` if `m = 1` and `0` otherwise — the pointwise evaluation of
the convolution inversion `μ * ζ = 1`. -/
theorem moebius_divisor_sum_int (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if m = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  rcases eq_or_ne m 1 with h | h <;> simp [h]

/-- The complex form of the detector, as consumed in the expansions. -/
theorem moebius_divisor_sum_complex (m : ℕ) :
    (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      if m = 1 then 1 else 0 := by
  have h := moebius_divisor_sum_int m
  exact_mod_cast h

/-- **The coprimality detector** in the operational form: summing `μ` over the
common divisors of `n` and `q` detects `Nat.Coprime n q`. Requires
`1 ≤ q` (at `q = 0` the divisor finset is empty and the identity fails). -/
theorem moebius_coprime_detector (n q : ℕ) (hq : 1 ≤ q) :
    (∑ e ∈ q.divisors.filter (· ∣ n), ((ArithmeticFunction.moebius e : ℤ) : ℂ)) =
      if n.Coprime q then 1 else 0 := by
  -- the filter over q.divisors is exactly the divisors of the gcd
  have hfilter : q.divisors.filter (· ∣ n) = (n.gcd q).divisors := by
    ext e
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · intro ⟨⟨heq, _⟩, hen⟩
      exact ⟨⟨hen, heq⟩, (Nat.gcd_pos_of_pos_right n (by omega : 0 < q)).ne'⟩
    · intro ⟨hdvd, hg0⟩
      exact ⟨⟨hdvd.2, by omega⟩, hdvd.1⟩
  rw [hfilter, moebius_divisor_sum_complex]

end MoebiusKernel

section VarianceIdentity

/-- **The class sum** over the window `Ico M (M+N)`, indexed by a point of
`ZMod q`: the sum of coefficients in the congruence class of `x`. This is the
`ZMod`-indexed form; the `%`-congruence bridge to the frozen style is a
separate lemma. -/
def classSumZ (q : ℕ) (M N : ℕ) (cf : ℕ → ℂ) (x : ZMod q) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), if (n : ZMod q) = x then cf n else 0

/-- **Regrouping**: the character sum is the sum over classes of `χ(x) Z'(x)`.
The proof is the Kronecker collapse after swapping the two finite sums. -/
theorem characterSum_eq_sum_classes (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    characterSum q M N cf χ = ∑ x : ZMod q, χ x * classSumZ q M N cf x := by
  classical
  symm
  calc ∑ x : ZMod q, χ x * classSumZ q M N cf x
      = ∑ x : ZMod q, ∑ n ∈ Finset.Ico M (M + N),
          χ x * (if (n : ZMod q) = x then cf n else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [classSumZ, Finset.mul_sum]
    _ = ∑ n ∈ Finset.Ico M (M + N), ∑ x : ZMod q,
          χ x * (if (n : ZMod q) = x then cf n else 0) :=
        Finset.sum_comm
    _ = ∑ n ∈ Finset.Ico M (M + N), cf n * χ (n : ZMod q) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.sum_eq_single ((n : ZMod q)) _ _]
        · rw [if_pos rfl]
          ring
        · intro x _ hxne
          rw [if_neg (Ne.symm hxne)]
          exact mul_zero _
        · simp
    _ = characterSum q M N cf χ := rfl


/-- **The character expansion of a class sum** (exact): for `x` a unit,
`φ(q)·Z'(x)` is the sum over all characters of `χ⁻¹(x) S(χ)`. The inverse
character appears through the pointwise orthogonality `inner_char_sum`. -/
theorem character_expansion_at_unit (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ)
    (x : ZMod q) (hx : IsUnit x) :
    (q.totient : ℂ) * classSumZ q M N cf x =
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * characterSum q M N cf χ := by
  classical
  symm
  calc ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * characterSum q M N cf χ
      = ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x *
          ∑ y : ZMod q, χ y * classSumZ q M N cf y :=
        Finset.sum_congr rfl (fun χ _ =>
          congrArg (χ⁻¹ x * ·) (characterSum_eq_sum_classes q M N cf χ))
    _ = ∑ y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
          χ⁻¹ x * (χ y * classSumZ q M N cf y) := by
        rw [Finset.sum_congr rfl (fun χ _ => Finset.mul_sum _ _ _), Finset.sum_comm]
    _ = ∑ y : ZMod q, (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y) *
          classSumZ q M N cf y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        ring
    _ = ∑ y : ZMod q, (if x = y then (q.totient : ℂ) else 0) *
          classSumZ q M N cf y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have ih := inner_char_sum q x y
        rw [ih]
        simp only [hx, and_true]
    _ = (q.totient : ℂ) * classSumZ q M N cf x := by
        rw [Finset.sum_eq_single x _ _]
        · rw [if_pos rfl]
        · intro y _ hyne
          rw [if_neg (Ne.symm hyne)]
          exact zero_mul _
        · simp

/-- **The trivial character's sum is the coprime sum** — since `1` is the
unit-indicator as a `MulChar` on `ZMod q`. -/
theorem characterSum_one_eq (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ) :
    characterSum q M N cf (1 : DirichletCharacter ℂ q) =
      ∑ n ∈ Finset.Ico M (M + N), if IsUnit (n : ZMod q) then cf n else 0 := by
  classical
  unfold characterSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hu : IsUnit (n : ZMod q)
  · rw [if_pos hu, MulChar.one_apply hu, mul_one]
  · rw [if_neg hu, MulChar.map_nonunit _ hu, mul_zero]

/-- **The deviation expansion** (exact): at a unit `x`, the deviation of the
class sum from the coprime mean is `(1/φ(q))` times the sum over non-principal
characters. Written multiplicatively to avoid division. -/
theorem deviation_expansion (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ)
    (x : ZMod q) (hx : IsUnit x) :
    (q.totient : ℂ) * (classSumZ q M N cf x -
        (q.totient : ℂ)⁻¹ * characterSum q M N cf (1 : DirichletCharacter ℂ q)) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ⁻¹ x * characterSum q M N cf χ := by
  classical
  rw [mul_sub, character_expansion_at_unit q M N cf x hx]
  have hone : (q.totient : ℂ) * ((q.totient : ℂ)⁻¹ *
      characterSum q M N cf (1 : DirichletCharacter ℂ q)) =
      characterSum q M N cf (1 : DirichletCharacter ℂ q) := by
    have hpos : (q.totient : ℂ) ≠ 0 := by
      have hp : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
      exact_mod_cast Nat.ne_of_gt hp
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  rw [hone]
  -- split off the principal character from the full sum
  have hsplit : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * characterSum q M N cf χ =
      ((1 : DirichletCharacter ℂ q)⁻¹) x * characterSum q M N cf (1 : DirichletCharacter ℂ q) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ⁻¹ x * characterSum q M N cf χ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ => χ = 1) (fun χ => χ⁻¹ x * characterSum q M N cf χ)]
    have hsingle : ∑ χ ∈ Finset.univ.filter (fun χ => χ = 1),
        χ⁻¹ x * characterSum q M N cf χ =
        ((1 : DirichletCharacter ℂ q)⁻¹) x * characterSum q M N cf (1 : DirichletCharacter ℂ q) := by
      have hf1 : Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ = 1) = {1} := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hf1, Finset.sum_singleton]
    rw [hsingle]
  rw [hsplit]
  have h1x : ((1 : DirichletCharacter ℂ q)⁻¹) x * characterSum q M N cf (1 : DirichletCharacter ℂ q) =
      characterSum q M N cf (1 : DirichletCharacter ℂ q) := by
    have hinv : ((1 : DirichletCharacter ℂ q)⁻¹) = 1 := inv_one
    rw [hinv, MulChar.one_apply hx, one_mul]
  rw [h1x]
  ring

/-- **First orthogonality over points**: the sum of a character over all of
`ZMod q` is `φ(q)` for the trivial character and `0` otherwise. Non-unit
terms vanish, so this is also the sum over units. Directly from mathlib's
finite-ring character sums. -/
theorem sum_character_points (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, ψ x = if ψ = 1 then (q.totient : ℂ) else 0 := by
  classical
  by_cases h : ψ = 1
  · rw [if_pos h, h, MulChar.sum_one_eq_card_units]
    have hc := ZMod.card_units_eq_totient q
    exact_mod_cast hc
  · rw [if_neg h]
    exact MulChar.sum_eq_zero_of_ne_one h

/-- **The scaled-deviation expansion** in direct form: at a unit `x`,
`φ(q)·Z'(x) − S(1)` is the sum over non-principal characters. -/
theorem scaled_deviation_expansion (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ)
    (x : ZMod q) (hx : IsUnit x) :
    (q.totient : ℂ) * classSumZ q M N cf x -
        characterSum q M N cf (1 : DirichletCharacter ℂ q) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ⁻¹ x * characterSum q M N cf χ := by
  have h := deviation_expansion q M N cf x hx
  rw [mul_sub] at h
  have hpos : (q.totient : ℂ) ≠ 0 := by
    have hp : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast Nat.ne_of_gt hp
  rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul] at h
  exact h

/-- **The Parseval variance identity** (scaled form, complex accumulation):
the sum over coprime classes of the squared scaled deviation equals `φ(q)`
times the sum over non-principal characters of `‖S(χ)‖²`. Exact — no
inequality. This is the dual of `orthogonality_V_complex`, with the roles of
points and characters interchanged; the inner orthogonality is the first
orthogonality over points. -/
theorem variance_parseval_complex (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ) :
    ((∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ‖(q.totient : ℂ) * classSumZ q M N cf x -
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ((‖characterSum q M N cf χ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  -- abbreviations
  set G : Finset (DirichletCharacter ℂ q) :=
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) with hG
  set S : DirichletCharacter ℂ q → ℂ := characterSum q M N cf with hS
  set D : ZMod q → ℂ := fun x =>
    (q.totient : ℂ) * classSumZ q M N cf x - S (1 : DirichletCharacter ℂ q) with hD
  -- step A: the cast real sum is the sum of star·self products
  have hA : ((∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖D x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, star (D x) * D x := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.ofReal_pow, RCLike.star_def]
    exact (Complex.conj_mul' (D x)).symm
  -- step B: the expansion of D at units
  have hB : ∀ x : ZMod q, IsUnit x → D x = ∑ χ ∈ G, χ⁻¹ x * S χ := by
    intro x hx
    exact scaled_deviation_expansion q M N cf x hx
  -- step C: the conjugate expansion at units
  have hC : ∀ x : ZMod q, IsUnit x → star (D x) = ∑ χ ∈ G, χ x * star (S χ) := by
    intro x hx
    rw [hB x hx, star_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    have hstar : star ((χ⁻¹) x) = χ x := by
      have := MulChar.star_apply' (χ⁻¹ : DirichletCharacter ℂ q) x
      rwa [inv_inv] at this
    rw [star_mul, hstar]
    ring
  -- the main computation
  have hmain : ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, star (D x) * D x =
      (q.totient : ℂ) * ∑ χ ∈ G, star (S χ) * S χ := by
    calc ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, star (D x) * D x
        = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            (∑ χ₁ ∈ G, χ₁ x * star (S χ₁)) * (∑ χ₂ ∈ G, χ₂⁻¹ x * S χ₂) := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [Finset.mem_filter] at hx
          rw [hC x hx.2, hB x hx.2]
      _ = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            ∑ χ₁ ∈ G, ∑ χ₂ ∈ G,
              (χ₁ x * star (S χ₁)) * (χ₂⁻¹ x * S χ₂) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul_sum]
      _ = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            ∑ χ₁ ∈ G, ∑ χ₂ ∈ G,
              star (S χ₁) * S χ₂ * ((χ₁ * χ₂⁻¹) x) := by
          refine Finset.sum_congr rfl (fun x _ =>
            Finset.sum_congr rfl (fun χ₁ _ =>
              Finset.sum_congr rfl (fun χ₂ _ => ?_)))
          rw [MulChar.mul_apply]
          ring
      _ = ∑ χ₁ ∈ G, ∑ χ₂ ∈ G,
            star (S χ₁) * S χ₂ *
              ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, (χ₁ * χ₂⁻¹) x := by
          -- swap the point sum inside and factor
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ χ₁ ∈ G, ∑ χ₂ ∈ G,
            star (S χ₁) * S χ₂ *
              (if χ₁ * χ₂⁻¹ = 1 then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun χ₁ _ =>
            Finset.sum_congr rfl (fun χ₂ _ => ?_))
          congr 1
          -- the filtered point sum equals the full sum (non-units vanish),
          -- then first orthogonality
          have hfull : ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
              (χ₁ * χ₂⁻¹) x = ∑ x : ZMod q, (χ₁ * χ₂⁻¹) x := by
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hxn => ?_)
            rw [Finset.mem_filter] at hxn
            exact MulChar.map_nonunit _ (fun hu => hxn ⟨Finset.mem_univ x, hu⟩)
          rw [hfull, sum_character_points]
      _ = ∑ χ₁ ∈ G, star (S χ₁) * S χ₁ * (q.totient : ℂ) := by
          refine Finset.sum_congr rfl (fun χ₁ hg1 => ?_)
          rw [Finset.sum_eq_single χ₁ _ _]
          · have hd : χ₁ * χ₁⁻¹ = 1 := mul_inv_cancel χ₁
            rw [hd]
            rw [if_pos rfl]
          · intro χ₂ hg2 hne
            have hne2 : χ₁ * χ₂⁻¹ ≠ 1 := by
              intro heq
              exact hne (eq_of_mul_inv_eq_one (a := χ₁) (b := χ₂) heq).symm
            rw [if_neg hne2]
            exact mul_zero _
          · intro hnot
            exact absurd hg1 hnot
      _ = (q.totient : ℂ) * ∑ χ₁ ∈ G, star (S χ₁) * S χ₁ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
          ring
  -- assemble
  rw [hA, hmain]
  refine congrArg ((q.totient : ℂ) * ·) ?_
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  rw [Complex.ofReal_pow, RCLike.star_def]
  exact Complex.conj_mul' (S χ)


/-- **The variance identity, real-valued and division-free**:
`φ(q)·Σ_{x unit} ‖Z'(x) − M‖² = Σ_{χ≠1} ‖S(χ)‖²` in `ℝ`, where the mean
`M` is `φ(q)⁻¹·S(1)`. This is the classical exact identity at the heart of
the coprime large sieve. Derived from `variance_parseval_complex` by
unscaling the deviation and pushing the real casts through. -/
theorem variance_identity_real (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ) :
    (q.totient : ℝ) *
        ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ‖classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖characterSum q M N cf χ‖ ^ 2 := by
  classical
  have hp : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hpR : (q.totient : ℝ) ≠ 0 := by positivity
  -- the scaled deviation is φ times the true deviation, pointwise
  have hscale : ∀ x : ZMod q,
      (q.totient : ℂ) * classSumZ q M N cf x -
          characterSum q M N cf (1 : DirichletCharacter ℂ q) =
        (q.totient : ℂ) * (classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
          characterSum q M N cf (1 : DirichletCharacter ℂ q)) := by
    intro x
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hpC, one_mul]
  -- hence the squared norms scale by φ²
  have hnorm : ∀ x : ZMod q,
      ‖(q.totient : ℂ) * classSumZ q M N cf x -
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 =
        (q.totient : ℝ) ^ 2 *
          ‖classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 := by
    intro x
    rw [hscale x, norm_mul]
    have hnn : ‖(q.totient : ℂ)‖ = (q.totient : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hnn, mul_pow]
  -- convert the complex Parseval identity to ℝ
  have hP := variance_parseval_complex q M N cf
  -- push the RHS into a single real cast
  have hcastR : (q.totient : ℂ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ((‖characterSum q M N cf χ‖ ^ 2 : ℝ) : ℂ) =
      (((q.totient : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖characterSum q M N cf χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  rw [hcastR] at hP
  -- the cast is injective
  have hreal : (∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ‖(q.totient : ℂ) * classSumZ q M N cf x -
          characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 : ℝ) =
      (q.totient : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖characterSum q M N cf χ‖ ^ 2 :=
    Complex.ofReal_injective hP
  -- substitute the scaling and cancel one φ
  rw [Finset.sum_congr rfl (fun x _ => hnorm x)] at hreal
  rw [← Finset.mul_sum] at hreal
  -- hreal : φ² · Σ‖dev‖² = φ · Σ‖S‖²; cancel φ
  have h2 : (q.totient : ℝ) ^ 2 *
        ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ‖classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 =
      (q.totient : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖characterSum q M N cf χ‖ ^ 2 := hreal
  have h3 : (q.totient : ℝ) ^ 2 *
        ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ‖classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 =
      (q.totient : ℝ) * ((q.totient : ℝ) *
        ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ‖classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2) := by
    ring
  rw [h3] at h2
  exact mul_left_cancel₀ hpR h2


end VarianceIdentity

section ImprimitiveExpansion

/-- **The induced character at coprime naturals**: for `χ₀` of level `d ∣ q`
and `n` coprime to `q`, the induced character agrees with `χ₀` at `n`. This
is the coprimality half of the pointwise decomposition; the other half is
annihilation at non-coprime `n`. -/
theorem changeLevel_apply_coprime_nat (q d : ℕ) [NeZero q] (hdvd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (n : ℕ) (hcop : n.Coprime q) :
    (changeLevel hdvd χ₀) (n : ZMod q) = χ₀ (n : ZMod d) := by
  classical
  have hic : IsCoprime (n : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast hcop
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hdvd hic
  rw [show ((n : ℤ) : ZMod q) = (n : ZMod q) from Int.cast_natCast n] at h
  rw [show ((n : ℤ) : ZMod d) = (n : ZMod d) from Int.cast_natCast n] at h
  exact h

/-- **The pointwise decomposition**: the induced character at `n` is `χ₀(n)`
times the Möbius coprimality detector — exact for every `n`, coprime or not. -/
theorem changeLevel_apply_eq_primitive_mul_detector (q d : ℕ) [NeZero q] (hdvd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (n : ℕ) (hq : 1 ≤ q) :
    (changeLevel hdvd χ₀) (n : ZMod q) =
      χ₀ (n : ZMod d) *
        (∑ e ∈ q.divisors.filter (· ∣ n), ((ArithmeticFunction.moebius e : ℤ) : ℂ)) := by
  classical
  rw [moebius_coprime_detector n q hq]
  by_cases hcop : n.Coprime q
  · rw [if_pos hcop, mul_one]
    exact changeLevel_apply_coprime_nat q d hdvd χ₀ n hcop
  · rw [if_neg hcop, mul_zero]
    exact MulChar.map_nonunit _ (fun hu => hcop ((isUnit_iff_coprime n q).mp hu))

/-- **The dilated character sum**: the sum of `cf(e·m)·χ₀(m)` over the `m`
with `e·m` in the window. The window preimage is written in filter form —
the exact integer endpoints are irrelevant at this stage, since the identity
holds for this exact finset whatever it is. -/
def dilatedCharacterSum (d M N : ℕ) (cf : ℕ → ℂ) (χ₀ : DirichletCharacter ℂ d)
    (e : ℕ) : ℂ :=
  ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
    cf (e * m) * χ₀ (m : ZMod d)

/-- **The window-dilation finset identity**: the `e`-divisible elements of the
window are exactly the image under `m ↦ e·m` of the dilation preimage.
Requires `1 ≤ e`. -/
theorem window_filter_dvd_eq_image (e M N : ℕ) (he : 1 ≤ e) :
    (Finset.Ico M (M + N)).filter (e ∣ ·) =
      ((Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N))).image (e * ·) := by
  classical
  ext n
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · intro ⟨hnW, hndvd⟩
    obtain ⟨m, hm⟩ := hndvd
    refine ⟨m, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
      · calc m ≤ e * m := Nat.le_mul_of_pos_left m he
          _ = n := hm.symm
          _ < M + N := (Finset.mem_Ico.mp hnW).2
      · rw [← hm]
        exact hnW
    · exact hm.symm
  · intro ⟨m, hmm, hmn⟩
    rw [Finset.mem_filter] at hmm
    subst hmn
    exact ⟨hmm.2, ⟨m, rfl⟩⟩

/-- **The Möbius expansion of an induced character sum** (exact finite
algebra): the character sum of `changeLevel hdvd χ₀` over the window is the
divisor sum over `e ∣ q` of `μ(e)·χ₀(e)` times the dilated character sum.
This is the exact content of the imprimitive reduction — no inequality. -/
theorem characterSum_changeLevel_expansion (q d M N : ℕ) [NeZero q] (hdvd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (cf : ℕ → ℂ) (hq : 1 ≤ q) :
    characterSum q M N cf (changeLevel hdvd χ₀) =
      ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) *
        dilatedCharacterSum d M N cf χ₀ e := by
  classical
  unfold characterSum dilatedCharacterSum
  -- step 1: substitute the pointwise decomposition and multiply in
  have step1 : ∀ n : ℕ, cf n * (changeLevel hdvd χ₀) (n : ZMod q) =
      ∑ e ∈ q.divisors.filter (· ∣ n),
        cf n * χ₀ (n : ZMod d) * ((ArithmeticFunction.moebius e : ℤ) : ℂ) := by
    intro n
    rw [changeLevel_apply_eq_primitive_mul_detector q d hdvd χ₀ n hq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  calc ∑ n ∈ Finset.Ico M (M + N), cf n * (changeLevel hdvd χ₀) (n : ZMod q)
      = ∑ n ∈ Finset.Ico M (M + N), ∑ e ∈ q.divisors.filter (· ∣ n),
          cf n * χ₀ (n : ZMod d) * ((ArithmeticFunction.moebius e : ℤ) : ℂ) :=
        Finset.sum_congr rfl (fun n _ => step1 n)
    _ = ∑ n ∈ Finset.Ico M (M + N), ∑ e ∈ q.divisors,
          (if e ∣ n then cf n * χ₀ (n : ZMod d) *
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.sum_filter]
    _ = ∑ e ∈ q.divisors, ∑ n ∈ Finset.Ico M (M + N),
          (if e ∣ n then cf n * χ₀ (n : ZMod d) *
            ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ q.divisors, ∑ n ∈ (Finset.Ico M (M + N)).filter (e ∣ ·),
          cf n * χ₀ (n : ZMod d) * ((ArithmeticFunction.moebius e : ℤ) : ℂ) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.sum_filter]
    _ = ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ n ∈ (Finset.Ico M (M + N)).filter (e ∣ ·), cf n * χ₀ (n : ZMod d) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        ring
    _ = ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
            cf (e * m) * χ₀ ((e * m : ℕ) : ZMod d) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        congr 1
        have hepos : 1 ≤ e := Nat.pos_of_mem_divisors he
        have hdil : ∑ n ∈ (Finset.Ico M (M + N)).filter (e ∣ ·), cf n * χ₀ (n : ZMod d) =
            ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
              cf (e * m) * χ₀ ((e * m : ℕ) : ZMod d) := by
          rw [window_filter_dvd_eq_image e M N hepos]
          exact Finset.sum_image (fun x _ y _ hxy => Nat.mul_left_cancel (by omega : 0 < e) hxy)
        rw [hdil]
    _ = ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
            cf (e * m) * (χ₀ (e : ZMod d) * χ₀ (m : ZMod d)) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun m _ => ?_)
        congr 1
        rw [Nat.cast_mul, map_mul]
    _ = ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) *
          ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
            cf (e * m) * χ₀ (m : ZMod d) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hfactor : ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
            cf (e * m) * (χ₀ (e : ZMod d) * χ₀ (m : ZMod d)) =
            χ₀ (e : ZMod d) * ∑ m ∈ (Finset.Ico 0 (M + N)).filter (fun m => e * m ∈ Finset.Ico M (M + N)),
              cf (e * m) * χ₀ (m : ZMod d) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          ring
        rw [hfactor]
        ring
    _ = ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) *
          dilatedCharacterSum d M N cf χ₀ e := rfl


/-- **The per-character divisor-weight inequality**: the squared norm of an
induced character sum is at most the divisor count of `q` times the sum of
squared dilated sums — the triangle inequality followed by the counting
Cauchy–Schwarz. The weights `|μ(e)| ≤ 1` and `‖χ₀(e)‖ ≤ 1` are absorbed
pointwise. This is the exact output of the imprimitive reduction consumed by
the per-modulus assembly. -/
theorem norm_sq_characterSum_changeLevel_le (q d M N : ℕ) [NeZero q] (hdvd : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (cf : ℕ → ℂ) (hq : 1 ≤ q) :
    ‖characterSum q M N cf (changeLevel hdvd χ₀)‖ ^ 2 ≤
      (q.divisors.card : ℝ) *
        ∑ e ∈ q.divisors, ‖dilatedCharacterSum d M N cf χ₀ e‖ ^ 2 := by
  classical
  rw [characterSum_changeLevel_expansion q d M N hdvd χ₀ cf hq]
  set T : ℕ → ℂ := fun e => dilatedCharacterSum d M N cf χ₀ e with hT
  -- the pointwise weight bounds
  have hm : ∀ e : ℕ, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
    intro e
    have h2 : |(ArithmeticFunction.moebius e : ℤ)| ≤ 1 := abs_moebius_le_one
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast h2
  have hterm : ∀ e ∈ q.divisors,
      ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) * T e‖ ≤ ‖T e‖ := by
    intro e _
    rw [norm_mul, norm_mul]
    have hc : ‖χ₀ (e : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ₀ _
    calc ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ * ‖χ₀ (e : ZMod d)‖ * ‖T e‖
        ≤ 1 * 1 * ‖T e‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul (hm e) hc (norm_nonneg _) zero_le_one
      _ = ‖T e‖ := by rw [one_mul, one_mul]
  -- triangle + comparison
  have hsum : ‖∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) * T e‖ ≤
      ∑ e ∈ q.divisors, ‖T e‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
  -- square both sides (everything nonneg)
  have hsq : ‖∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) * T e‖ ^ 2 ≤
      (∑ e ∈ q.divisors, ‖T e‖) ^ 2 := by
    have hnn : 0 ≤ ‖∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * χ₀ (e : ZMod d) * T e‖ :=
      norm_nonneg _
    nlinarith [hsum, hnn]
  -- the counting Cauchy–Schwarz
  have hcs : (∑ e ∈ q.divisors, ‖T e‖) ^ 2 ≤
      (q.divisors.card : ℝ) * ∑ e ∈ q.divisors, ‖T e‖ ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq q.divisors (fun e => ‖T e‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    rw [mul_comm (∑ e ∈ q.divisors, ‖T e‖ ^ 2) ((q.divisors.card : ℝ))] at h
    exact h
  exact le_trans hsq hcs


end ImprimitiveExpansion

section CoprimeClassForm

/-- **The class sum in natural-congruence form**: coefficients summed over
`n ≡ a [MOD q]` in the window. This is the classical indexing of the
variance large sieve. -/
def classSumNat (q M N : ℕ) (cf : ℕ → ℂ) (a : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico M (M + N), if n ≡ a [MOD q] then cf n else 0

/-- The `ZMod`-indexed class sum at a natural cast is the natural-congruence
class sum — the conditions are the same congruence by
`ZMod.natCast_eq_natCast_iff`. -/
theorem classSumZ_natCast (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ) (a : ℕ) :
    classSumZ q M N cf (a : ZMod q) = classSumNat q M N cf a := by
  classical
  unfold classSumZ classSumNat
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases h : (n : ZMod q) = (a : ZMod q)
  · rw [if_pos h, if_pos ((ZMod.natCast_eq_natCast_iff n a q).mp h)]
  · rw [if_neg h, if_neg (fun hh => h ((ZMod.natCast_eq_natCast_iff n a q).mpr hh))]

/-- **The units of `ZMod q` are the casts of coprime naturals below `q`** —
the finset-level reindexing behind every coprime-residue-class sum. -/
theorem units_filter_eq_image_coprime (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (ZMod q)).filter IsUnit =
      ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a : ℕ => (a : ZMod q)) := by
  classical
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · intro ⟨_, hxu⟩
    refine ⟨x.val, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hlt : x.val < q := ZMod.val_lt x
      refine ⟨hlt, ?_⟩
      have hcast : (x.val : ZMod q) = x := ZMod.natCast_zmod_val x
      rw [← hcast] at hxu
      exact (isUnit_iff_coprime x.val q).mp hxu
    · exact ZMod.natCast_zmod_val x
  · intro ⟨a, ha, hxa⟩
    rw [Finset.mem_filter, Finset.mem_range] at ha
    subst hxa
    exact ⟨Finset.mem_univ _, (isUnit_iff_coprime a q).mpr ha.2⟩

/-- **Reindexing a sum over units as a sum over coprime naturals in range.** -/
theorem sum_units_eq_sum_coprime_range (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, f x =
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f (a : ZMod q) := by
  classical
  rw [units_filter_eq_image_coprime q]
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod q))
      ((Finset.range q).filter (fun a => a.Coprime q) : Finset ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have hab2 : ((a : ZMod q)) = (b : ZMod q) := hab
    have hval : ((a : ZMod q)).val = ((b : ZMod q)).val := congrArg ZMod.val hab2
    rw [ZMod.val_cast_of_lt ha.1, ZMod.val_cast_of_lt hb.1] at hval
    exact hval
  rw [Finset.sum_image hinj]

/-- The coprime sum of coefficients: `S(1)` in natural form. -/
theorem characterSum_one_eq_coprime_nat (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ) :
    characterSum q M N cf (1 : DirichletCharacter ℂ q) =
      ∑ n ∈ Finset.Ico M (M + N), if n.Coprime q then cf n else 0 := by
  classical
  rw [characterSum_one_eq q M N cf]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases h : IsUnit (n : ZMod q)
  · rw [if_pos h, if_pos ((isUnit_iff_coprime n q).mp h)]
  · rw [if_neg h, if_neg (fun hh => h ((isUnit_iff_coprime n q).mpr hh))]

/-- **The variance identity in classical coprime-class form** — the exact
theorem at the heart of the coprime large sieve, indexed as the literature
indexes it: the `φ(q)`-weighted sum over coprime residue classes `a` of the
squared deviation of the class sum from the coprime mean equals the sum over
non-principal characters of `‖S(χ)‖²`. -/
theorem variance_identity_coprime_classes (q M N : ℕ) [NeZero q] (cf : ℕ → ℂ) :
    (q.totient : ℝ) *
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖classSumNat q M N cf a - (q.totient : ℂ)⁻¹ *
            characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2 =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖characterSum q M N cf χ‖ ^ 2 := by
  classical
  rw [← variance_identity_real q M N cf]
  congr 1
  rw [sum_units_eq_sum_coprime_range q
    (fun x => ‖classSumZ q M N cf x - (q.totient : ℂ)⁻¹ *
      characterSum q M N cf (1 : DirichletCharacter ℂ q)‖ ^ 2)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [classSumZ_natCast q M N cf a]

end CoprimeClassForm


end PsiQ2
