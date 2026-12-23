import PsiQ2.SophieGermain.LowerBound.TypeI
import PsiQ2.SophieGermain.LowerBound.ConductorReorganization
import PsiQ2.SophieGermain.LowerBound.CoprimeReduction
import PsiQ2.SophieGermain.LowerBound.DivisorArithmetic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# The Bombieri–Vinogradov assembly, conditional on the small-conductor input (Brief 65)

This module assembles Koukoulopoulos' proof of the Bombieri–Vinogradov theorem
(GSM 203, chapter 26, book pages 278–286), as extracted in
`docs/sg_character_large_sieve.md` §21.1, from the pieces already
machine-checked:

- the short pieces `Λ_{≤U}` and `Λ♯` in progressions (`TypeI.lean`, Brief 64);
- the bilinear piece `Λ♭` at large conductors, Corollary 26.7
  (`corollary26_7_holds_windowed`, Brief 63);
- the small-conductor input, Theorem 26.4, which is **not proved**: it enters
  only as the hypothesis `smallConductorInput_obligation` (Brief 60, frozen in
  `KFrameInterface.lean`).

**Honesty frame.** The final theorem `bombieriVinogradov_of_smallConductorInput`
is **conditional**. Its one hypothesis is a genuine analytic statement
(Siegel–Walfisz strength, ineffective in the literature) that the project has
not proved and does not claim. Given that hypothesis it is a distribution
statement about primes; without it, nothing about primes in progressions is
proved. It is not the Sophie Germain conjecture and not evidence for it. It
does not discharge `wellFactorableBV_obligation`, `typeI_obligation` or any
Chen-chain input. The Brun survivor lower bound remains the project's only
unconditional lower-bound result.

Everything in this module other than that final theorem is unconditional and
elementary: finite algebra, character orthogonality, and explicit inequalities.

The project proves the `Δ_Λ` form (the counterpart of the source's (26.5)),
with the maximum over every `y ≤ x`. The source's statement with
`π(y; q, a) − li(y)/φ(q)` needs the Prime Number Theorem and is not attempted.
-/

namespace PsiQ2

open Finset

noncomputable section

attribute [local instance 10] Classical.propDecidable

namespace BVAssembly

open Vaughan TypeI

section Linearity

/-! ## WS1.1 Linearity and the decomposition of `Λ` -/

/-- **Homogeneity** of the discrepancy. -/
theorem apDiscrepancy_smul (c : ℂ) (f : ℕ → ℂ) (y q a : ℕ) :
    apDiscrepancy (fun n => c * f n) y q a = c * apDiscrepancy f y q a := by
  unfold apDiscrepancy
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The discrepancy at `y` only sees the sequence on `[1, y]`. -/
theorem apDiscrepancy_congr_of_le {f g : ℕ → ℂ} {y : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ y → f n = g n) (q a : ℕ) :
    apDiscrepancy f y q a = apDiscrepancy g y q a := by
  have hsum : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ n ∈ (Finset.Icc 1 y).filter P, f n = ∑ n ∈ (Finset.Icc 1 y).filter P, g n := by
    intro P _
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact h n hn'.1 hn'.2
  unfold apDiscrepancy
  rw [hsum, hsum]

/-- **Vaughan's decomposition, pointwise** — `Λ = Λ_{≤U} + Λ♯ + Λ♭` at every
`n ≥ 1`, with the source's `Λ♯` (`lambdaSharpBook`). Exact algebra:
`vaughan_identity`, packaged in `lambdaSharp_eq_book_add`. -/
theorem mangoldtSeq_eq_pieces (U V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    mangoldtSeq n =
      truncMangoldtBelow U n + lambdaSharpBook U V n + lambdaFlat U V n := by
  have h := lambdaSharp_eq_book_add U V hn
  unfold lambdaSharp at h
  rw [eq_add_of_sub_eq h, add_comm (lambdaSharpBook U V n)]

/-- **The discrepancy of `Λ` splits into the three pieces.** -/
theorem apDiscrepancy_mangoldtSeq_eq (U V : ℝ) (y q a : ℕ) :
    apDiscrepancy mangoldtSeq y q a =
      apDiscrepancy (truncMangoldtBelow U) y q a +
        apDiscrepancy (lambdaSharpBook U V) y q a +
          apDiscrepancy (lambdaFlat U V) y q a := by
  rw [← apDiscrepancy_add, ← apDiscrepancy_add]
  exact apDiscrepancy_congr (fun n hn => mangoldtSeq_eq_pieces U V hn) y q a

/-- **The triangle inequality for the three pieces.** -/
theorem norm_apDiscrepancy_mangoldtSeq_le (U V : ℝ) (y q a : ℕ) :
    ‖apDiscrepancy mangoldtSeq y q a‖ ≤
      ‖apDiscrepancy (truncMangoldtBelow U) y q a‖ +
        ‖apDiscrepancy (lambdaSharpBook U V) y q a‖ +
          ‖apDiscrepancy (lambdaFlat U V) y q a‖ := by
  rw [apDiscrepancy_mangoldtSeq_eq U V]
  have h1 := norm_add_le (apDiscrepancy (truncMangoldtBelow U) y q a +
    apDiscrepancy (lambdaSharpBook U V) y q a) (apDiscrepancy (lambdaFlat U V) y q a)
  have h2 := norm_add_le (apDiscrepancy (truncMangoldtBelow U) y q a)
    (apDiscrepancy (lambdaSharpBook U V) y q a)
  linarith

end Linearity

section CharacterExpansion

/-! ## WS1.2 The character expansion (26.3) -/

/-- **Orthogonality at natural numbers** — for `a` coprime to `q`,
`Σ_χ χ(a⁻¹)χ(n)` is `φ(q)` on the class of `a` and `0` off it. -/
theorem sum_characters_inv_mul (q : ℕ) [NeZero q] (a n : ℕ) (ha : Nat.Coprime a q) :
    ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) =
      if Nat.ModEq q n a then (Nat.totient q : ℂ) else 0 := by
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime a q).mpr ha)]
  by_cases h : Nat.ModEq q n a
  · rw [ite_eq_left h, ite_eq_left ((ZMod.natCast_eq_natCast_iff a n q).mpr h.symm)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((ZMod.natCast_eq_natCast_iff a n q).mp h').symm)]

/-- The principal character at a natural number is the coprimality indicator. -/
theorem one_character_apply_natCast (q : ℕ) [NeZero q] (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if Nat.Coprime n q then 1 else 0 := by
  by_cases h : Nat.Coprime n q
  · rw [ite_eq_left h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)
  · rw [ite_eq_right h]
    exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu))

/-- The inverse of a reduced class is a unit. -/
theorem isUnit_inv_natCast (q : ℕ) [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) :
    IsUnit ((a : ZMod q)⁻¹) := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod q), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu⟩

/-- **The full character sum** — `Σ_χ χ(a⁻¹) Σ_{n≤y} f(n)χ(n)` is `φ(q)` times
the class sum. -/
theorem sum_all_characters_eq (f : ℕ → ℂ) (y q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    ∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc 1 y, f n * χ (n : ZMod q) =
      (Nat.totient q : ℂ) *
        ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.ModEq q n a), f n := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ n ∈ Finset.Icc 1 y,
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * (f n * χ (n : ZMod q)) =
        if Nat.ModEq q n a then (Nat.totient q : ℂ) * f n else 0 := by
    intro n _
    have hrw : ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * (f n * χ (n : ZMod q)) =
        f n * ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [hrw, sum_characters_inv_mul q a n ha]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]

/-- **The principal term** — `χ₀(a⁻¹) Σ_{n≤y} f(n)χ₀(n)` is the coprime sum. -/
theorem principal_term_eq (f : ℕ → ℂ) (y q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
        ∑ n ∈ Finset.Icc 1 y, f n * (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.Coprime n q), f n := by
  rw [MulChar.one_apply (isUnit_inv_natCast q ha), one_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [one_character_apply_natCast]
  split_ifs <;> ring

/-- **The character expansion (26.3)** — for `a` coprime to `q`,

`Δ_f(y; q, a) = (1/φ(q)) Σ_{χ ≠ χ₀} χ(a⁻¹) Σ_{n ≤ y} f(n)χ(n)`.

The principal character contributes exactly the coprime mean. Exact algebra. -/
theorem apDiscrepancy_eq_sum_nontrivial_characters (f : ℕ → ℂ) (y q a : ℕ) [NeZero q]
    (ha : Nat.Coprime a q) :
    apDiscrepancy f y q a = (Nat.totient q : ℂ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc 1 y, f n * χ (n : ZMod q) := by
  set g : DirichletCharacter ℂ q → ℂ := fun χ =>
    χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc 1 y, f n * χ (n : ZMod q) with hg
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (DirichletCharacter ℂ q)) (fun χ => χ ≠ 1) g
  have hone : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => ¬ χ ≠ 1), g χ = g 1 := by
    apply Finset.sum_eq_single_of_mem 1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr rfl⟩)
    intro b hb hne
    exact absurd (not_not.mp (Finset.mem_filter.mp hb).2) hne
  rw [hone] at hsplit
  have hall : ∑ χ : DirichletCharacter ℂ q, g χ =
      (Nat.totient q : ℂ) *
        ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.ModEq q n a), f n :=
    sum_all_characters_eq f y q a ha
  have hg1 : g 1 = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.Coprime n q), f n :=
    principal_term_eq f y q a ha
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hnt : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ ≠ 1), g χ =
        (Nat.totient q : ℂ) *
          ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.ModEq q n a), f n -
        ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.Coprime n q), f n := by
    rw [← hall, ← hg1, ← hsplit]
    ring
  rw [hnt, mul_sub, inv_mul_cancel_left₀ hφ]
  rfl

/-- **The character bound** — `|Δ_f(y; q, a)| ≤ (1/φ(q)) Σ_χ |Σ_{n≤y} f(n)χ(n)|`,
the principal character included on the right (every term is nonnegative). -/
theorem norm_apDiscrepancy_le_sum_characters (f : ℕ → ℂ) (y q a : ℕ) [NeZero q]
    (ha : Nat.Coprime a q) :
    ‖apDiscrepancy f y q a‖ ≤ (Nat.totient q : ℝ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Finset.Icc 1 y, f n * χ (n : ZMod q)‖ := by
  rw [apDiscrepancy_eq_sum_nontrivial_characters f y q a ha, norm_mul, norm_inv,
    Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun χ : DirichletCharacter ℂ q => χ ≠ 1) Finset.univ)
    (fun _ _ _ => norm_nonneg _))
  apply Finset.sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

end CharacterExpansion

section PrimitiveReduction

/-! ## WS1.3 Reduction to primitive characters, with the restriction inside

The form used: for `d ∣ q` and `ξ` a character mod `d`,
`Σ_{n ≤ y} c(n)·(ξ induced to q)(n) = Σ_{n ≤ y} c(n)·ξ(n)·1_{(n, q/d) = 1}`,
the source's `χ(n) = 1_{(n,q)=1}ξ(n) = 1_{(n,q/d)=1}ξ(n)` (book page 282). The
second equality holds because `ξ` vanishes off the units mod `d`. -/

/-- A sum over `[1, y]` is the sum over `[0, y]` when the summand vanishes at `0`. -/
theorem sum_Icc_one_eq_sum_range {g : ℕ → ℂ} (h0 : g 0 = 0) (y : ℕ) :
    ∑ n ∈ Finset.Icc 1 y, g n = ∑ n ∈ Finset.range (y + 1), g n := by
  apply Finset.sum_subset
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn hn'
    have h : n = 0 := by
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc] at hn'
      omega
    rw [h, h0]

/-- The twisted sum of `Λ♭` up to `y` is the restricted twisted sum at `r = 1`. -/
theorem sum_lambdaFlat_eq_restrictedTwistedSum_one (U V : ℝ) (q y : ℕ)
    (χ : DirichletCharacter ℂ q) :
    ∑ n ∈ Finset.Icc 1 y, lambdaFlat U V n * χ (n : ZMod q) =
      restrictedTwistedSum q y (lambdaFlat U V) χ 1 := by
  unfold restrictedTwistedSum
  rw [sum_Icc_one_eq_sum_range (by rw [lambdaFlat_apply_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro n _
  rw [ite_eq_left (Nat.coprime_one_right n)]

/-- Every partial sum in the window `√x ≤ y ≤ x` is at most the windowed maximum. -/
theorem norm_restrictedTwistedSum_le_windowedMax (q x y : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) (hyx : y ≤ x) (hy : Real.sqrt x ≤ y) :
    ‖restrictedTwistedSum q y c χ r‖ ≤ windowedMaxRestricted q x c χ r := by
  unfold windowedMaxRestricted
  rw [← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y => ‖restrictedTwistedSum q y c χ r‖₊)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy⟩))

/-- **The induced character, with the restriction inside** — for `d ∣ q`,
the restricted twisted sum of the character induced from `ξ` (mod `d`), at
`r = 1`, is the restricted twisted sum of `ξ` at `r = q/d`. -/
theorem restrictedTwistedSum_changeLevel (q d y : ℕ) [NeZero q] (hdvd : d ∣ q) (c : ℕ → ℂ)
    (ξ : DirichletCharacter ℂ d) :
    restrictedTwistedSum q y c (DirichletCharacter.changeLevel hdvd ξ) 1 =
      restrictedTwistedSum d y c ξ (q / d) := by
  unfold restrictedTwistedSum
  apply Finset.sum_congr rfl
  intro n _
  rw [ite_eq_left (Nat.coprime_one_right n)]
  by_cases hq : Nat.Coprime n q
  · have hr : Nat.Coprime n (q / d) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd) hq
    rw [ite_eq_left hr, changeLevel_apply_coprime_nat q d hdvd ξ n hq]
  · rw [MulChar.map_nonunit _ (fun hu => hq ((ZMod.isUnit_iff_coprime n q).mp hu)), mul_zero]
    by_cases hr : Nat.Coprime n (q / d)
    · have hd : ¬ Nat.Coprime n d := by
        intro hd
        apply hq
        have h := Nat.Coprime.mul_right hd hr
        rwa [Nat.mul_div_cancel' hdvd] at h
      rw [ite_eq_left hr,
        MulChar.map_nonunit _ (fun hu => hd ((ZMod.isUnit_iff_coprime n d).mp hu)), mul_zero]
    · rw [ite_eq_right hr]

/-- The windowed maximum of an induced character is that of its source, with
the restriction `q/d`. -/
theorem windowedMaxRestricted_changeLevel (q d x : ℕ) [NeZero q] (hdvd : d ∣ q)
    (c : ℕ → ℂ) (ξ : DirichletCharacter ℂ d) :
    windowedMaxRestricted q x c (DirichletCharacter.changeLevel hdvd ξ) 1 =
      windowedMaxRestricted d x c ξ (q / d) := by
  unfold windowedMaxRestricted
  simp only [restrictedTwistedSum_changeLevel q d _ hdvd c ξ]

/-- **The sum over all characters mod `q`, by primitive inducer** — each
character mod `q` is induced by exactly one primitive character `ξ` of
conductor `d ∣ q`; `sum_characters_eq_primitive_sources` (Brief 54). -/
theorem sum_windowedMax_all_characters_eq (q x : ℕ) [NeZero q] (c : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, windowedMaxRestricted q x c χ 1 =
      ∑ d ∈ q.divisors,
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
          windowedMaxRestricted d x c ξ (q / d) := by
  have h := sum_characters_eq_primitive_sources q
    (fun {q'} χ => ((windowedMaxRestricted q' x c χ 1 : ℝ) : ℂ))
  apply Complex.ofReal_injective
  push_cast
  rw [h, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun ξ _ => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  simp only [dite_eq_left hdq]
  rw [windowedMaxRestricted_changeLevel q d x hdq]

end PrimitiveReduction

section Regrouping

/-! ## WS1.4 Regrouping by conductor -/

/-- **Regrouping `q = d·m`** — a sum over moduli `q ≤ Q` and divisors `d ∣ q`
is a sum over cofactors `m ≤ Q` and `d ≤ Q/m`. Exact finite algebra. -/
theorem sum_Icc_sum_divisors_eq (Q : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d (q / d) =
      ∑ m ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 (Q / m), g d m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 / p.2, p.2⟩) (fun p => ⟨p.2 * p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hq1, hqQ⟩, hdvd, _⟩ := hp
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hq1
    have hdq : d ≤ q := Nat.le_of_dvd hq1 hdvd
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ q / d := Nat.div_pos hdq hd1
    refine ⟨⟨hm1, (Nat.div_le_self q d).trans hqQ⟩, hd1, ?_⟩
    rw [Nat.le_div_iff_mul_le hm1, hmul]
    exact hqQ
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hm1, _⟩, hd1, hdQ⟩ := hp
    have hle : d * m ≤ Q := (Nat.le_div_iff_mul_le hm1).mp hdQ
    exact ⟨⟨Nat.mul_pos hd1 hm1, hle⟩, Nat.dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩
  · rintro ⟨q, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    simp only [Nat.mul_div_cancel' hp.2.1]
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [Nat.mul_div_cancel_left m hp.2.1]
  · rintro ⟨q, d⟩ _
    rfl

end Regrouping

end BVAssembly

end

end PsiQ2
