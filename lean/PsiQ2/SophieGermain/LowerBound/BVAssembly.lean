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

section Counting

/-! ## WS2 inputs: elementary counts -/

/-- **A partial-summation bound** — if the partial sums of a nonnegative
sequence satisfy `Σ_{m≤k} a(m) ≤ c·k` for every `k`, then
`Σ_{m≤R} a(m)/m² ≤ 3c`. Proved by induction on `R` with the invariant
`Σ_{m≤R} a(m)/m² ≤ 2c(1 − 1/(R+1)) + A(R)/(R+1)²`. -/
theorem sum_div_sq_le_of_partial_le (a : ℕ → ℝ) (c : ℝ) (ha : ∀ m, 0 ≤ a m)
    (hA : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 k, a m ≤ c * k) (R : ℕ) :
    ∑ m ∈ Finset.Icc 1 R, a m / (m : ℝ) ^ 2 ≤ 3 * c := by
  have hc : 0 ≤ c := by
    have h1 := hA 1
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one] at h1
    exact (ha 1).trans h1
  have hinv : ∀ R : ℕ, ∑ m ∈ Finset.Icc 1 R, a m / (m : ℝ) ^ 2 ≤
      2 * c * (1 - 1 / ((R : ℝ) + 1)) +
        (∑ m ∈ Finset.Icc 1 R, a m) / ((R : ℝ) + 1) ^ 2 := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hA' := hA (R + 1)
      rw [Finset.sum_Icc_succ_top (by omega)] at hA'
      set S := ∑ m ∈ Finset.Icc 1 R, a m / (m : ℝ) ^ 2
      set A := ∑ m ∈ Finset.Icc 1 R, a m
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun m _ => ha m
      set r : ℝ := (R : ℝ) + 1 with hr
      have hr0 : 0 < r := by positivity
      have hcast : ((R + 1 : ℕ) : ℝ) = r := by push_cast; ring
      rw [hcast] at hA' ⊢
      set A' := A + a (R + 1) with hA'def
      have hA'0 : 0 ≤ A' := add_nonneg hA0 (ha _)
      have key : A' / r ^ 2 - A' / (r + 1) ^ 2 ≤ 2 * c * (1 / r - 1 / (r + 1)) := by
        have e1 : A' / r ^ 2 - A' / (r + 1) ^ 2 = A' * (2 * r + 1) / (r ^ 2 * (r + 1) ^ 2) := by
          field_simp
          ring
        have e2 : 2 * c * (1 / r - 1 / (r + 1)) =
            2 * c * r * (r + 1) / (r ^ 2 * (r + 1) ^ 2) := by
          field_simp
          ring
        rw [e1, e2]
        apply (div_le_div_iff_of_pos_right (by positivity)).mpr
        have hm := mul_le_mul_of_nonneg_right hA' (by linarith : (0 : ℝ) ≤ 2 * r + 1)
        nlinarith [mul_nonneg hc hr0.le]
      have hsplit : (A + a (R + 1)) / r ^ 2 = A / r ^ 2 + a (R + 1) / r ^ 2 := add_div _ _ _
      have e3 : 2 * c * (1 - 1 / (r + 1)) = 2 * c * (1 - 1 / r) + 2 * c * (1 / r - 1 / (r + 1)) := by
        ring
      rw [e3]
      linarith
  have h := hinv R
  have hAR := hA R
  have hR0 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hfrac : (∑ m ∈ Finset.Icc 1 R, a m) / ((R : ℝ) + 1) ^ 2 ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    have hRsq : (R : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    have := mul_le_mul_of_nonneg_left hRsq hc
    linarith
  have hone : 2 * c * (1 - 1 / ((R : ℝ) + 1)) ≤ 2 * c := by
    have : 0 ≤ 1 / ((R : ℝ) + 1) := by positivity
    nlinarith
  linarith

/-- **`Σ_{m≤R} 1/(m·φ(m)) ≤ 3e`** — from `Σ_{m≤k} m/φ(m) ≤ e·k`
(`sum_div_totient_le_exp_mul`, Brief 54) by the partial-summation bound. The
source uses the convergence of this sum, unstated, in the last step of
(26.13). -/
theorem sum_inv_mul_totient_le (R : ℕ) :
    ∑ m ∈ Finset.Icc 1 R, 1 / ((m : ℝ) * (Nat.totient m : ℝ)) ≤ 3 * Real.exp 1 := by
  have h := sum_div_sq_le_of_partial_le (fun m => (m : ℝ) / (Nat.totient m : ℝ)) (Real.exp 1)
    (fun m => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun k => sum_div_totient_le_exp_mul k) R
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hφ : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  field_simp

/-- There are at most `φ(d)` primitive characters mod `d`. -/
theorem card_primitive_le_totient (d : ℕ) [NeZero d] :
    (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      (fun ξ => ξ.IsPrimitive)).card : ℝ) ≤ Nat.totient d := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  rw [Nat.card_eq_fintype_card] at h
  exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, h])

end Counting

section PerModulus

/-! ## WS2 The bound for one modulus -/

/-- **The primitive windowed sum** `Σ*_{ξ (mod d)} S_m(x, ξ)` of the source
(book pages 282–283), with `S_m(x, ξ)` the windowed maximum of
`Σ_{n≤y} Λ♭(n)ξ(n)1_{(n,m)=1}` over `√x ≤ y ≤ x`. -/
def primWindowedSum (x : ℕ) (U V : ℝ) (d m : ℕ) : ℝ :=
  ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
    windowedMaxRestricted d x (lambdaFlat U V) ξ m

theorem primWindowedSum_nonneg (x : ℕ) (U V : ℝ) (d m : ℕ) :
    0 ≤ primWindowedSum x U V d m :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

/-- **`Λ♭` in the window, by primitive inducers** — for `√x ≤ y ≤ x` and `a`
coprime to `q`,
`|Δ_{Λ♭}(y; q, a)| ≤ (1/φ(q)) Σ_{d ∣ q} Σ*_{ξ (mod d)} S_{q/d}(x, ξ)`.
The source's bound (book page 282), with the principal character included. -/
theorem norm_apDiscrepancy_lambdaFlat_le (U V : ℝ) (x y q a : ℕ) [NeZero q]
    (ha : Nat.Coprime a q) (hyx : y ≤ x) (hy : Real.sqrt x ≤ y) :
    ‖apDiscrepancy (lambdaFlat U V) y q a‖ ≤
      (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, primWindowedSum x U V d (q / d) := by
  refine (norm_apDiscrepancy_le_sum_characters _ y q a ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  unfold primWindowedSum
  rw [← sum_windowedMax_all_characters_eq q x (lambdaFlat U V)]
  apply Finset.sum_le_sum
  intro χ _
  rw [sum_lambdaFlat_eq_restrictedTwistedSum_one]
  exact norm_restrictedTwistedSum_le_windowedMax q x y _ χ 1 hyx hy

/-- **One modulus, one point** — for `y ≤ x` and `a` coprime to `q`,
`|Δ_Λ(y; q, a)|` is at most `(log 4 + 4)√x` (the range `y < √x`, by Chebyshev)
plus `(log 4 + 4)U + 3UV·log x` (the short pieces, Brief 64) plus the
primitive-inducer bound for `Λ♭`. -/
theorem norm_apDiscrepancy_mangoldtSeq_le_split (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (x y q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) (hyx : y ≤ x) :
    ‖apDiscrepancy mangoldtSeq y q a‖ ≤
      (Real.log 4 + 4) * Real.sqrt x + ((Real.log 4 + 4) * U + 3 * (U * V) * Real.log x) +
        (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, primWindowedSum x U V d (q / d) := by
  have hc4 : 0 ≤ Real.log 4 + 4 := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hH : 0 ≤ (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, primWindowedSum x U V d (q / d) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun d _ => primWindowedSum_nonneg x U V d _)
  have hUV : 0 ≤ (Real.log 4 + 4) * U + 3 * (U * V) * Real.log x := by
    have := Real.log_natCast_nonneg x
    have : 0 ≤ U * V := mul_nonneg (by linarith) (by linarith)
    positivity
  have hs : 0 ≤ (Real.log 4 + 4) * Real.sqrt x := mul_nonneg hc4 (Real.sqrt_nonneg _)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hy : (y : ℝ) < Real.sqrt x
  · have heq : apDiscrepancy mangoldtSeq y q a =
        apDiscrepancy (truncMangoldtBelow (Real.sqrt x)) y q a := by
      apply apDiscrepancy_congr_of_le
      intro n _ hn
      have hnx : (n : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hn) hy.le
      unfold truncMangoldtBelow mangoldtSeq
      rw [ite_eq_left hnx]
    rw [heq]
    have h := apDiscrepancy_truncMangoldtBelow_le_mul (Real.sqrt x) (Real.sqrt_nonneg _) y q a
    linarith
  · have hy' : Real.sqrt x ≤ y := not_lt.mp hy
    have h1 := apDiscrepancy_truncMangoldtBelow_le_mul U (by linarith) y q a
    have h2 := norm_apDiscrepancy_lambdaSharpBook_le U V hU hV x y q a hyx hq1 ha
    have h3 := norm_apDiscrepancy_lambdaFlat_le U V x y q a ha hyx hy'
    have h0 := norm_apDiscrepancy_mangoldtSeq_le U V y q a
    linarith

/-- **One modulus** — the maximal discrepancy of `Λ` modulo `q`, over `y ≤ x`
and the reduced classes, by the same bound. -/
theorem maxDiscrepancy_mangoldtSeq_le (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) (x q : ℕ)
    (hq : 1 ≤ q) :
    maxDiscrepancy mangoldtSeq x q ≤
      (Real.log 4 + 4) * Real.sqrt x + ((Real.log 4 + 4) * U + 3 * (U * V) * Real.log x) +
        (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, primWindowedSum x U V d (q / d) := by
  have : NeZero q := ⟨by omega⟩
  exact maxDiscrepancy_le _ _ _ _ fun y hy a ha =>
    norm_apDiscrepancy_mangoldtSeq_le_split U V hU hV x y q a ha hy

/-- **Regrouping with `φ(dm) ≥ φ(d)φ(m)`** — the source's (26.11) step
(book page 283): a sum over `q ≤ Q` of `(1/φ(q)) Σ_{d ∣ q} P(d, q/d)` is at
most `Σ_{m ≤ Q} (1/φ(m)) Σ_{d ≤ Q/m} P(d, m)/φ(d)`, for nonnegative `P`. -/
theorem sum_inv_totient_sum_divisors_le (Q : ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ d m, 0 ≤ P d m) :
    ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, P d (q / d) ≤
      ∑ m ∈ Finset.Icc 1 Q, (Nat.totient m : ℝ)⁻¹ *
        ∑ d ∈ Finset.Icc 1 (Q / m), (Nat.totient d : ℝ)⁻¹ * P d m := by
  calc ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, P d (q / d)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          (Nat.totient (q / d) : ℝ)⁻¹ * ((Nat.totient d : ℝ)⁻¹ * P d (q / d)) := by
        apply Finset.sum_le_sum
        intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro d hd
        have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hq0 : q ≠ 0 := (Nat.mem_divisors.mp hd).2
        have hd1 : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq0)
        have hm1 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdq) hd1
        have hφd : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
        have hφm : (0 : ℝ) < Nat.totient (q / d) := by exact_mod_cast Nat.totient_pos.mpr hm1
        have hsup : (Nat.totient (q / d) : ℝ) * Nat.totient d ≤ Nat.totient q := by
          have h := Nat.totient_super_multiplicative d (q / d)
          rw [Nat.mul_div_cancel' hdq] at h
          rw [mul_comm]
          exact_mod_cast h
        have hinv : (Nat.totient q : ℝ)⁻¹ ≤
            (Nat.totient (q / d) : ℝ)⁻¹ * (Nat.totient d : ℝ)⁻¹ := by
          rw [← mul_inv]
          exact inv_anti₀ (mul_pos hφm hφd) hsup
        calc (Nat.totient q : ℝ)⁻¹ * P d (q / d)
            ≤ ((Nat.totient (q / d) : ℝ)⁻¹ * (Nat.totient d : ℝ)⁻¹) * P d (q / d) :=
              mul_le_mul_of_nonneg_right hinv (hP _ _)
          _ = (Nat.totient (q / d) : ℝ)⁻¹ * ((Nat.totient d : ℝ)⁻¹ * P d (q / d)) := by ring
    _ = ∑ m ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 (Q / m),
          (Nat.totient m : ℝ)⁻¹ * ((Nat.totient d : ℝ)⁻¹ * P d m) :=
        sum_Icc_sum_divisors_eq Q
          (fun d m => (Nat.totient m : ℝ)⁻¹ * ((Nat.totient d : ℝ)⁻¹ * P d m))
    _ = ∑ m ∈ Finset.Icc 1 Q, (Nat.totient m : ℝ)⁻¹ *
          ∑ d ∈ Finset.Icc 1 (Q / m), (Nat.totient d : ℝ)⁻¹ * P d m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]

end PerModulus

section Conductors

/-! ## WS2 Small and large conductors -/

/-- **Small conductors** — if every windowed maximum at modulus `d ≤ L` with
restriction `m` is at most `κ`, then
`Σ_{d ≤ N, d ≤ L} (1/φ(d)) Σ*_{ξ (mod d)} S_m(x, ξ) ≤ L·κ`. There are at most
`φ(d)` primitive characters mod `d`, which the weight `1/φ(d)` absorbs. -/
theorem small_conductor_sum_le (x N m : ℕ) (U V L κ : ℝ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hsmall : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ L → ∀ ξ : DirichletCharacter ℂ d,
      windowedMaxRestricted d x (lambdaFlat U V) ξ m ≤ κ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (d : ℝ) ≤ L),
      (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤ L * κ := by
  have hterm : ∀ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (d : ℝ) ≤ L),
      (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤ κ := by
    intro d hd
    obtain ⟨hdI, hdL⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have : NeZero d := ⟨by omega⟩
    have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hP : primWindowedSum x U V d m ≤
        (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          (fun ξ => ξ.IsPrimitive)).card : ℝ) * κ := by
      unfold primWindowedSum
      have h := Finset.sum_le_card_nsmul
        ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive))
        (fun ξ => windowedMaxRestricted d x (lambdaFlat U V) ξ m) κ
        (fun ξ _ => hsmall d hd1 hdL ξ)
      rwa [nsmul_eq_mul] at h
    have hP2 : primWindowedSum x U V d m ≤ Nat.totient d * κ :=
      hP.trans (mul_le_mul_of_nonneg_right (card_primitive_le_totient d) hκ)
    rw [inv_mul_le_iff₀ hφ]
    exact hP2
  refine (Finset.sum_le_card_nsmul _ _ κ hterm).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hκ
  have hsub : (Finset.Icc 1 N).filter (fun d : ℕ => (d : ℝ) ≤ L) ⊆ Finset.Icc 1 ⌊L⌋₊ := by
    intro d hd
    obtain ⟨hdI, hdL⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdI).1, Nat.le_floor hdL⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hL)

/-- **One dyadic shell** — for `j ≥ 1` and conductors `d ∈ (2^{j−1}, 2^j]` with
`d > L`: `1/φ(d) ≤ (d/φ(d))/2^{j−1}`, and Corollary 26.7 at level `2^j` gives
`Σ (1/φ(d)) Σ*_ξ S_m(x, ξ) ≤ 1800(2x/L + 2x/√U + 2x/√V + 2·2^j√x)(log x)³`. -/
theorem shell_sum_le (x m j : ℕ) (U V L : ℝ) (hx : 2 ≤ x) (hU : 1 ≤ U) (hUx : U ≤ (x : ℝ))
    (hV : 1 ≤ V) (hVx : V ≤ (x : ℝ)) (hL : 0 < L) (hj : 1 ≤ j) (T : Finset ℕ)
    (hT : ∀ d ∈ T, 2 ^ (j - 1) < d ∧ d ≤ 2 ^ j ∧ L < (d : ℝ)) :
    ∑ d ∈ T, (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤
      1800 * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
        2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 := by
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hrhs : 0 ≤ 1800 * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
      2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 := by
    apply mul_nonneg _ (pow_nonneg hlog 3)
    apply mul_nonneg (by norm_num)
    have h1 : 0 ≤ 2 * (x : ℝ) / L := div_nonneg (by positivity) hL.le
    have h2 : 0 ≤ 2 * (x : ℝ) / Real.sqrt U := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ 2 * (x : ℝ) / Real.sqrt V := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h4 : 0 ≤ 2 * (2 : ℝ) ^ j * Real.sqrt x := by positivity
    linarith
  rcases T.eq_empty_or_nonempty with hT0 | ⟨d₀, hd₀⟩
  · rw [hT0, Finset.sum_empty]
    exact hrhs
  set s : ℝ := (2 : ℝ) ^ (j - 1) with hs
  have hs0 : 0 < s := by positivity
  have h2j : (2 : ℝ) ^ j = 2 * s := by
    rw [hs, ← pow_succ']
    congr 1
    omega
  have hLs : L ≤ 2 * s := by
    rw [← h2j]
    exact ((hT d₀ hd₀).2.2.trans_le (by exact_mod_cast (hT d₀ hd₀).2.1)).le
  -- step 1: 1/φ(d) ≤ (d/φ(d))/2^{j−1}
  have hstep1 : ∑ d ∈ T, (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤
      s⁻¹ * ∑ d ∈ Finset.Icc 1 (2 ^ j : ℕ),
        ((d : ℝ) / (Nat.totient d : ℝ)) * primWindowedSum x U V d m := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := T) ?_ ?_)
    · apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hlow, _, _⟩ := hT d hd
      have hsd : s < (d : ℝ) := by rw [hs]; exact_mod_cast hlow
      have hd0 : (0 : ℝ) < d := hs0.trans hsd
      have hφ : (0 : ℝ) < Nat.totient d := by
        exact_mod_cast Nat.totient_pos.mpr (by exact_mod_cast hd0)
      have hP := primWindowedSum_nonneg x U V d m
      have heq : (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m =
          (d : ℝ)⁻¹ * (((d : ℝ) / (Nat.totient d : ℝ)) * primWindowedSum x U V d m) := by
        field_simp
      rw [heq]
      apply mul_le_mul_of_nonneg_right (inv_anti₀ hs0 hsd.le)
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hP
    · intro d hd
      obtain ⟨hlow, hup, _⟩ := hT d hd
      exact Finset.mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hlow, hup⟩
    · intro d _ _
      exact mul_nonneg (inv_nonneg.mpr hs0.le)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (primWindowedSum_nonneg x U V d m))
  -- step 2: Corollary 26.7 at level 2^j
  have hQ : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hcor := corollary26_7_holds_windowed x (2 ^ j) m U V hx hQ hU hUx hV hVx
  push_cast at hcor
  have hstep2 : s⁻¹ * ∑ d ∈ Finset.Icc 1 (2 ^ j : ℕ),
        ((d : ℝ) / (Nat.totient d : ℝ)) * primWindowedSum x U V d m ≤
      s⁻¹ * (1800 * ((x : ℝ) + (2 : ℝ) ^ j * x / Real.sqrt U +
        (2 : ℝ) ^ j * x / Real.sqrt V + ((2 : ℝ) ^ j) ^ 2 * Real.sqrt x) * (Real.log x) ^ 3) :=
    mul_le_mul_of_nonneg_left hcor (inv_nonneg.mpr hs0.le)
  -- step 3: the arithmetic of the shell
  have hstep3 : s⁻¹ * (1800 * ((x : ℝ) + (2 : ℝ) ^ j * x / Real.sqrt U +
        (2 : ℝ) ^ j * x / Real.sqrt V + ((2 : ℝ) ^ j) ^ 2 * Real.sqrt x) * (Real.log x) ^ 3) =
      1800 * (2 * x / (2 * s) + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
        2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 := by
    rw [h2j]
    field_simp
  have hxL : 2 * (x : ℝ) / (2 * s) ≤ 2 * x / L :=
    div_le_div_of_nonneg_left (by positivity) hL hLs
  have hstep4 : 1800 * (2 * x / (2 * s) + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
        2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 ≤
      1800 * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
        2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hlog 3)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith
  calc _ ≤ _ := hstep1
    _ ≤ _ := hstep2
    _ = _ := hstep3
    _ ≤ _ := hstep4

/-- `Σ_{1≤j≤J} 2^j ≤ 2^{J+1}`. -/
theorem sum_Icc_two_pow_le (J : ℕ) : ∑ j ∈ Finset.Icc 1 J, (2 : ℝ) ^ j ≤ 2 ^ (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ (2 : ℝ) (J + 1)]
    linarith

/-- **Large conductors** — for `L ≥ 1` and `N ≥ 0`, cutting `d ∈ (L, N]` into
dyadic shells `(2^{j−1}, 2^j]`, `1 ≤ j ≤ ⌊log₂ N⌋ + 1`, and applying
`shell_sum_le` to each:
`Σ_{L<d≤N} (1/φ(d)) Σ*_ξ S_m(x, ξ) ≤ 1800(log x)³((⌊log₂ N⌋+1)(2x/L + 2x/√U + 2x/√V) + 8N√x)`.
The source sums `2^{−j}` geometrically (book page 285); here each shell's
`2x/2^j` is bounded by `2x/L`, which costs one factor `log x`. -/
theorem large_conductor_sum_le (x N m : ℕ) (U V L : ℝ) (hx : 2 ≤ x) (hU : 1 ≤ U)
    (hUx : U ≤ (x : ℝ)) (hV : 1 ≤ V) (hVx : V ≤ (x : ℝ)) (hL : 1 ≤ L) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => L < (d : ℝ)),
        (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤
      1800 * (Real.log x) ^ 3 * (((Nat.log 2 N + 1 : ℕ) : ℝ) *
        (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V) + 8 * N * Real.sqrt x) := by
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hX : 0 ≤ 2 * (x : ℝ) / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V := by
    have h1 : 0 ≤ 2 * (x : ℝ) / L := div_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * (x : ℝ) / Real.sqrt U := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ 2 * (x : ℝ) / Real.sqrt V := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · rw [hN0, Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]
    apply mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlog 3))
    have := Real.sqrt_nonneg x
    positivity
  set J := Nat.log 2 N + 1 with hJ
  have hmaps : ∀ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => L < (d : ℝ)),
      Nat.clog 2 d ∈ Finset.Icc 1 J := by
    intro d hd
    obtain ⟨hdI, hdL⟩ := Finset.mem_filter.mp hd
    have hd2 : 1 < d := by exact_mod_cast (hL.trans_lt hdL)
    refine Finset.mem_Icc.mpr ⟨Nat.clog_pos (by norm_num) hd2, ?_⟩
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact ((Finset.mem_Icc.mp hdI).2.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) N)).le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ j ∈ Finset.Icc 1 J,
      ∑ d ∈ ((Finset.Icc 1 N).filter (fun d : ℕ => L < (d : ℝ))).filter
          (fun d => Nat.clog 2 d = j),
        (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤
      1800 * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
        2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 := by
    intro j hj
    apply shell_sum_le x m j U V L hx hU hUx hV hVx (by linarith) (Finset.mem_Icc.mp hj).1
    intro d hd
    obtain ⟨hd', hdj⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hdL⟩ := Finset.mem_filter.mp hd'
    have hd2 : 1 < d := by exact_mod_cast (hL.trans_lt hdL)
    refine ⟨?_, ?_, hdL⟩
    · have h := Nat.pow_pred_clog_lt_self 2 hd2
      rw [hdj, Nat.pred_eq_sub_one] at h
      exact h
    · have h := Nat.le_pow_clog (by norm_num : 1 < 2) d
      rw [hdj] at h
      exact h
  refine (Finset.sum_le_sum hshell).trans ?_
  have hsplit : ∀ j : ℕ, 1800 * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V +
      2 * (2 : ℝ) ^ j * Real.sqrt x) * (Real.log x) ^ 3 =
        1800 * (Real.log x) ^ 3 * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V) +
          (1800 * (Real.log x) ^ 3 * 2 * Real.sqrt x) * (2 : ℝ) ^ j := by
    intro j
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hgeom := sum_Icc_two_pow_le J
  have hpow : (2 : ℝ) ^ (J + 1) ≤ 4 * N := by
    have h := Nat.pow_log_le_self 2 hN.ne'
    have h' : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast h
    rw [hJ, pow_succ, pow_succ]
    linarith
  have hc : 0 ≤ 1800 * (Real.log x) ^ 3 * 2 * Real.sqrt x := by
    have := Real.sqrt_nonneg x
    have := pow_nonneg hlog 3
    positivity
  have hfin := mul_le_mul_of_nonneg_left (hgeom.trans hpow) hc
  have heq : 1800 * (Real.log x) ^ 3 * (((Nat.log 2 N + 1 : ℕ) : ℝ) *
      (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V) + 8 * N * Real.sqrt x) =
        (J : ℝ) * (1800 * (Real.log x) ^ 3 *
          (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V)) +
          1800 * (Real.log x) ^ 3 * 2 * Real.sqrt x * (4 * N) := by
    rw [hJ]
    ring
  rw [heq]
  linarith

end Conductors

section ExplicitAssembly

/-! ## WS2 The assembled explicit bound -/

/-- **The inner sum for one cofactor `m`** — splitting `d ≤ Q/m` at `L`:
at most `L·κ` from small conductors and
`1800(log x)³(3 log x·(2x/L + 2x/√U + 2x/√V) + 8(Q/m)√x)` from large ones. -/
theorem inner_conductor_sum_le (x Q m : ℕ) (U V L κ : ℝ) (hx : 2 ≤ x) (hQx : Q ≤ x)
    (hU : 1 ≤ U) (hUx : U ≤ (x : ℝ)) (hV : 1 ≤ V) (hVx : V ≤ (x : ℝ)) (hL : 1 ≤ L)
    (hκ : 0 ≤ κ)
    (hsmall : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ L → ∀ ξ : DirichletCharacter ℂ d,
      windowedMaxRestricted d x (lambdaFlat U V) ξ m ≤ κ) :
    ∑ d ∈ Finset.Icc 1 (Q / m), (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤
      L * κ + 1800 * (Real.log x) ^ 3 * (3 * Real.log x *
        (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V) +
          8 * ((Q : ℝ) / m) * Real.sqrt x) := by
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hX : 0 ≤ 2 * (x : ℝ) / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V := by
    have h1 : 0 ≤ 2 * (x : ℝ) / L := div_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * (x : ℝ) / Real.sqrt U := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ 2 * (x : ℝ) / Real.sqrt V := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Q / m))
    (fun d : ℕ => (d : ℝ) ≤ L)]
  have hcongr : (Finset.Icc 1 (Q / m)).filter (fun d : ℕ => ¬ (d : ℝ) ≤ L) =
      (Finset.Icc 1 (Q / m)).filter (fun d : ℕ => L < (d : ℝ)) :=
    Finset.filter_congr fun d _ => not_le
  rw [hcongr]
  have hs := small_conductor_sum_le x (Q / m) m U V L κ (by linarith) hκ hsmall
  have hl := large_conductor_sum_le x (Q / m) m U V L hx hU hUx hV hVx hL
  have hJ : (((Nat.log 2 (Q / m) + 1 : ℕ)) : ℝ) ≤ 3 * Real.log x := by
    have hle : Nat.log 2 (Q / m) ≤ Nat.log 2 x :=
      Nat.log_mono_right ((Nat.div_le_self Q m).trans hQx)
    have h1 : (((Nat.log 2 (Q / m) + 1 : ℕ)) : ℝ) ≤ ((Nat.log 2 x + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hle
    exact h1.trans (block_count_le_three_log x hx)
  have hN : ((Q / m : ℕ) : ℝ) ≤ (Q : ℝ) / m := Nat.cast_div_le
  have hbr : ((Nat.log 2 (Q / m) + 1 : ℕ) : ℝ) *
        (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V) +
        8 * ((Q / m : ℕ) : ℝ) * Real.sqrt x ≤
      3 * Real.log x * (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V) +
        8 * ((Q : ℝ) / m) * Real.sqrt x := by
    have h1 := mul_le_mul_of_nonneg_right hJ hX
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 8))
      (Real.sqrt_nonneg x)
    linarith
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hbr
    (mul_nonneg (by norm_num) (pow_nonneg hlog 3)))
  linarith

/-- **The assembled explicit bound** — for `x ≥ 2`, `Q ≤ x`, `U, V ∈ [1, x]`,
`L ≥ 1`, and `κ ≥ 0` bounding every windowed maximum of `Λ♭` at conductor
`d ≤ L` with restriction `m ≤ Q`:

`Σ_{q≤Q} max_{y≤x} max_{(a,q)=1} |Δ_Λ(y; q, a)|`
`  ≤ Q((log 4 + 4)√x + (log 4 + 4)U + 3UV log x)`
`  + e(1 + log Q)(Lκ + 5400(log x)⁴(2x/L + 2x/√U + 2x/√V))`
`  + 1800(log x)³·8√x·3eQ`.

Unconditional: the small-conductor input appears only as the hypothesis
`hsmall` on the number `κ`. -/
theorem sum_maxDiscrepancy_mangoldtSeq_le (x Q : ℕ) (U V L κ : ℝ) (hx : 2 ≤ x) (hQx : Q ≤ x)
    (hU : 1 ≤ U) (hUx : U ≤ (x : ℝ)) (hV : 1 ≤ V) (hVx : V ≤ (x : ℝ)) (hL : 1 ≤ L)
    (hκ : 0 ≤ κ)
    (hsmall : ∀ d m : ℕ, 1 ≤ d → (d : ℝ) ≤ L → m ≤ Q → ∀ ξ : DirichletCharacter ℂ d,
      windowedMaxRestricted d x (lambdaFlat U V) ξ m ≤ κ) :
    ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
      Q * ((Real.log 4 + 4) * Real.sqrt x + ((Real.log 4 + 4) * U + 3 * (U * V) * Real.log x)) +
        Real.exp 1 * (1 + Real.log Q) * (L * κ + 1800 * (Real.log x) ^ 3 * (3 * Real.log x) *
          (2 * x / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V)) +
        1800 * (Real.log x) ^ 3 * (8 * Real.sqrt x) * (3 * Real.exp 1 * Q) := by
  set E := (Real.log 4 + 4) * Real.sqrt x + ((Real.log 4 + 4) * U + 3 * (U * V) * Real.log x)
    with hE
  set X := 2 * (x : ℝ) / L + 2 * x / Real.sqrt U + 2 * x / Real.sqrt V with hXdef
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hX : 0 ≤ X := by
    have h1 : 0 ≤ 2 * (x : ℝ) / L := div_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * (x : ℝ) / Real.sqrt U := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ 2 * (x : ℝ) / Real.sqrt V := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  -- step A: one modulus at a time
  have hA : ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
      Q * E + ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ *
        ∑ d ∈ q.divisors, primWindowedSum x U V d (q / d) := by
    have h := Finset.sum_le_sum (s := Finset.Icc 1 Q) fun q hq =>
      maxDiscrepancy_mangoldtSeq_le U V hU hV x q (Finset.mem_Icc.mp hq).1
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  -- step B: regroup
  have hB := sum_inv_totient_sum_divisors_le Q (fun d m => primWindowedSum x U V d m)
    (fun d m => primWindowedSum_nonneg x U V d m)
  -- step C: the inner sums
  set K1 := L * κ + 1800 * (Real.log x) ^ 3 * (3 * Real.log x) * X with hK1
  set K2 := 1800 * (Real.log x) ^ 3 * (8 * Real.sqrt x) * Q with hK2
  have hC : ∀ m ∈ Finset.Icc 1 Q, (Nat.totient m : ℝ)⁻¹ *
        ∑ d ∈ Finset.Icc 1 (Q / m), (Nat.totient d : ℝ)⁻¹ * primWindowedSum x U V d m ≤
      K1 * (1 / (Nat.totient m : ℝ)) + K2 * (1 / ((m : ℝ) * (Nat.totient m : ℝ))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmQ : m ≤ Q := (Finset.mem_Icc.mp hm).2
    have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hin := inner_conductor_sum_le x Q m U V L κ hx hQx hU hUx hV hVx hL hκ
      (fun d hd hdL ξ => hsmall d m hd hdL hmQ ξ)
    refine (mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr hφ.le)).trans (le_of_eq ?_)
    rw [hK1, hK2, hXdef]
    field_simp
    ring
  have hK1n : 0 ≤ K1 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ L) hκ
    have := pow_nonneg hlog 3
    positivity
  have hK2n : 0 ≤ K2 := by
    have := Real.sqrt_nonneg x
    have := pow_nonneg hlog 3
    positivity
  have hD : ∑ m ∈ Finset.Icc 1 Q, (K1 * (1 / (Nat.totient m : ℝ)) +
        K2 * (1 / ((m : ℝ) * (Nat.totient m : ℝ)))) ≤
      K1 * (Real.exp 1 * (1 + Real.log Q)) + K2 * (3 * Real.exp 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_inv_totient_le_exp_mul_one_add_log Q) hK1n
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_mul_totient_le Q) hK2n
    linarith
  have hfinal := hA.trans (add_le_add_right (hB.trans ((Finset.sum_le_sum hC).trans hD)) _)
  refine hfinal.trans (le_of_eq ?_)
  rw [hK1, hK2]
  ring

end ExplicitAssembly

section Eventual

/-! ## WS3 Eventual inequalities, each with an explicit threshold -/

/-- `√(e^a) = e^{a/2}`. -/
theorem sqrt_exp_eq (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := by
  have h : Real.exp a = (Real.exp (a / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

/-- **Eventual inequality 1** (threshold `x ≥ e^{16}`) — for
`U = V = e^{√(log x)}`, the source's parameter choice (book page 286),
`U·V ≤ √x`. -/
theorem exp_sqrt_log_mul_self_le_sqrt (x : ℝ) (hx : Real.exp 16 ≤ x) :
    Real.exp (Real.sqrt (Real.log x)) * Real.exp (Real.sqrt (Real.log x)) ≤ Real.sqrt x := by
  have hx0 : 0 < x := (Real.exp_pos 16).trans_le hx
  have hl : 16 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hs := Real.sqrt_nonneg (Real.log x)
  have hss : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
    Real.mul_self_sqrt (by linarith)
  have h4 : 4 ≤ Real.sqrt (Real.log x) := by nlinarith
  rw [← Real.exp_add]
  conv_rhs => rw [← Real.exp_log hx0, sqrt_exp_eq]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **Eventual inequality 2** — `t^n ≤ e^{√t/2}` once `8n ≤ t^{1/4}`. With
`t = log x` this is the threshold `log x ≥ (8n)⁴` (see
`le_sqrt_sqrt_of_pow_four_le`), used to absorb the factor
`x/√U = x·e^{−√(log x)/2}`. -/
theorem rpow_le_exp_sqrt_half (n t : ℝ) (hn : 0 ≤ n) (ht : 0 < t)
    (h8 : 8 * n ≤ Real.sqrt (Real.sqrt t)) : t ^ n ≤ Real.exp (Real.sqrt t / 2) := by
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hr0 : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs0
  have hrr : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t :=
    Real.mul_self_sqrt hs0.le
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hlogr : Real.log (Real.sqrt (Real.sqrt t)) ≤ Real.sqrt (Real.sqrt t) - 1 :=
    Real.log_le_sub_one_of_pos hr0
  have hlogs : Real.log (Real.sqrt t) = 2 * Real.log (Real.sqrt (Real.sqrt t)) := by
    conv_lhs => rw [← hrr]
    rw [Real.log_mul hr0.ne' hr0.ne']
    ring
  have hlogt : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← hst]
    rw [Real.log_mul hs0.ne' hs0.ne']
    ring
  rw [Real.rpow_def_of_pos ht]
  apply Real.exp_le_exp.mpr
  rw [hlogt, hlogs]
  have h2 : n * Real.log (Real.sqrt (Real.sqrt t)) ≤ n * Real.sqrt (Real.sqrt t) :=
    mul_le_mul_of_nonneg_left (by linarith) hn
  have h3 : 8 * n * Real.sqrt (Real.sqrt t) ≤
      Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) :=
    mul_le_mul_of_nonneg_right h8 hr0.le
  nlinarith

/-- `(8n)⁴ ≤ t` gives `8n ≤ t^{1/4}`. -/
theorem le_sqrt_sqrt_of_pow_four_le (n t : ℝ) (hn : 0 ≤ n) (h : (8 * n) ^ 4 ≤ t) :
    8 * n ≤ Real.sqrt (Real.sqrt t) := by
  have h1 : Real.sqrt ((8 * n) ^ 4) = (8 * n) ^ 2 := by
    rw [show (8 * n) ^ 4 = ((8 * n) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h2 : Real.sqrt ((8 * n) ^ 2) = 8 * n := Real.sqrt_sq (by linarith)
  calc 8 * n = Real.sqrt (Real.sqrt ((8 * n) ^ 4)) := by rw [h1, h2]
    _ ≤ Real.sqrt (Real.sqrt t) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

/-- `1 + log Q ≤ 2 log x` for `Q ≤ x` and `log x ≥ 1`. -/
theorem one_add_log_le_two_log (x Q : ℕ) (hQx : Q ≤ x) (hl : 1 ≤ Real.log x) :
    1 + Real.log (Q : ℝ) ≤ 2 * Real.log x := by
  have := log_natCast_le_log_natCast hQx
  linarith

end Eventual

section Endpoint

/-! ## WS3 The conditional Bombieri–Vinogradov theorem -/

/-- **Bombieri–Vinogradov for `Λ`, conditional on the small-conductor input.**

**Conditional.** The one hypothesis is `smallConductorInput_obligation`
(`KFrameInterface.lean`, frozen at Brief 60): the bound
`S_r(x, χ) ≪_{A,C} x/(log x)^A` for moduli `q ≤ (log x)^C`, every character
and every `r ≤ x`, which in the source (Koukoulopoulos, Theorem 26.4, book
page 281) is a consequence of the Siegel–Walfisz theorem. The project has not
proved it and does not claim it; it is used only as the hypothesis `h`.

**Statement.** For every `A ≥ 1` there are `B, K > 0` and `x₀` such that for
`x ≥ x₀` and `Q ≤ √x/(log x)^B`,
`Σ_{q≤Q} max_{y≤x} max_{(a,q)=1} |Δ_Λ(y; q, a)| ≤ K·x/(log x)^A`,
with `Δ_Λ(y; q, a) = Σ_{n≤y, n≡a (q)} Λ(n) − (1/φ(q)) Σ_{n≤y, (n,q)=1} Λ(n)`,
the source's form (26.5) (book page 279); `B = A + 3`, the source's
exponent. The maximum runs over all `y ≤ x`; `y < √x` is bounded by
Chebyshev's estimate.

**What this is and is not.** It is a statement about the distribution of
primes in progressions on average, *given* the hypothesis; without it nothing
about primes in progressions is proved here. It is not the Sophie Germain
conjecture and not evidence for it. It does not discharge
`wellFactorableBV_obligation`, `typeI_obligation` or any Chen-chain input.
The Brun survivor lower bound remains the project's only unconditional
lower-bound result. -/
theorem bombieriVinogradov_of_smallConductorInput
    (h : smallConductorInput_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = A + 5 := ⟨_, rfl⟩
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = A + C + 1 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀, x₁, hx₁⟩ := h A' C (by linarith) (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨A + 3, 2 * (Real.log 4 + 4) + 3 + 2 * Real.exp 1 * (K₀ + 32400) +
    43200 * Real.exp 1, by nlinarith, max x₁ ⌈Real.exp ((8 * C) ^ 4)⌉₊, ?_⟩
  intro x hx Q hQ
  -- the threshold
  have hx1 : x₁ ≤ x := le_of_max_le_left hx
  have hxe : Real.exp ((8 * C) ^ 4) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hx)
  have hx0 : (0 : ℝ) < x := (Real.exp_pos _).trans_le hxe
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log (x : ℝ) := ⟨_, rfl⟩
  have hℓC : (8 * C) ^ 4 ≤ ℓ := by rw [hℓdef]; exact (Real.le_log_iff_exp_le hx0).mpr hxe
  have h16 : (16 : ℝ) ≤ (8 * C) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (8 * C) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hℓ16 : 16 ≤ ℓ := h16.trans hℓC
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hxe16 : Real.exp 16 ≤ (x : ℝ) := (Real.exp_le_exp.mpr h16).trans hxe
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ x := by
      have := Real.add_one_le_exp 16
      linarith
    exact_mod_cast this
  have hsqx : Real.sqrt x ≤ (x : ℝ) := by
    have hx1r : (1 : ℝ) ≤ x := by
      have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
      linarith
    calc Real.sqrt x ≤ Real.sqrt ((x : ℝ) * x) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_mul_self hx0.le
  rw [← hℓdef] at hQ
  rw [← hℓdef]
  -- the parameters U = V = u = e^{√log x}, L = (log x)^C, κ
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = Real.exp (Real.sqrt ℓ) := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hudef]; exact Real.one_le_exp (Real.sqrt_nonneg _)
  have huu : u * u ≤ Real.sqrt x := by
    rw [hudef, hℓdef]; exact exp_sqrt_log_mul_self_le_sqrt x hxe16
  have husx : u ≤ Real.sqrt x := (le_mul_of_one_le_right (by linarith) hu1).trans huu
  have hux : u ≤ (x : ℝ) := husx.trans hsqx
  have hLp : 0 < ℓ ^ C := Real.rpow_pos_of_pos hℓ0 C
  have hL1 : 1 ≤ ℓ ^ C := Real.one_le_rpow hℓ1 (by linarith)
  have hAp : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 A
  have hA'p : 0 < ℓ ^ A' := Real.rpow_pos_of_pos hℓ0 A'
  have hκ0 : 0 ≤ K₀ * x / ℓ ^ A' := div_nonneg (mul_nonneg hK₀.le hx0.le) hA'p.le
  -- Q ≤ x
  have hB1 : 1 ≤ ℓ ^ (A + 3) := Real.one_le_rpow hℓ1 (by linarith)
  have hQs : (Q : ℝ) ≤ Real.sqrt x := hQ.trans (div_le_self (Real.sqrt_nonneg _) hB1)
  have hQx : Q ≤ x := by exact_mod_cast hQs.trans hsqx
  -- the small-conductor input
  have hsmall : ∀ d m : ℕ, 1 ≤ d → (d : ℝ) ≤ ℓ ^ C → m ≤ Q →
      ∀ ξ : DirichletCharacter ℂ d,
        windowedMaxRestricted d x (lambdaFlat u u) ξ m ≤ K₀ * x / ℓ ^ A' := by
    intro d m hd hdL hmQ ξ
    have hV : Real.exp (Real.sqrt (Real.log x)) ≤ u := by rw [hudef, hℓdef]
    have hdL' : (d : ℝ) ≤ Real.log x ^ C := by rw [← hℓdef]; exact hdL
    have hb := hx₁ x hx1 u u hu1 hux hV hux d hd hdL' ξ m (hmQ.trans hQx)
    rw [← hℓdef] at hb
    exact hb
  have hmain := sum_maxDiscrepancy_mangoldtSeq_le x Q u u (ℓ ^ C) (K₀ * x / ℓ ^ A') hx2 hQx
    hu1 hux hu1 hux hL1 hκ0 hsmall
  rw [← hℓdef] at hmain
  -- powers of ℓ
  have hpow3 : ℓ ^ (A + 3) = ℓ ^ A * ℓ ^ 3 := by
    rw [Real.rpow_add hℓ0, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpowC : ℓ ^ C = ℓ ^ A * ℓ ^ 5 := by
    rw [hCdef, Real.rpow_add hℓ0, show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hpowA' : ℓ ^ A' = ℓ ^ A * ℓ ^ C * ℓ := by
    rw [hA'def, Real.rpow_add hℓ0, Real.rpow_add hℓ0, Real.rpow_one]
  -- the facts in terms of W = x/(log x)^A
  have hsq : Real.sqrt x * Real.sqrt x = (x : ℝ) := Real.mul_self_sqrt hx0.le
  have hF1 : (Q : ℝ) * Real.sqrt x * ℓ ^ 3 ≤ (x : ℝ) / ℓ ^ A := by
    have hpos : 0 < ℓ ^ A * ℓ ^ 3 := mul_pos hAp (pow_pos hℓ0 3)
    have hQ' : (Q : ℝ) ≤ Real.sqrt x / (ℓ ^ A * ℓ ^ 3) := by rw [← hpow3]; exact hQ
    have h1 := (le_div_iff₀ hpos).mp hQ'
    rw [le_div_iff₀ hAp]
    calc (Q : ℝ) * Real.sqrt x * ℓ ^ 3 * ℓ ^ A = (Q * (ℓ ^ A * ℓ ^ 3)) * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = x := hsq
  have hQsx0 : 0 ≤ (Q : ℝ) * Real.sqrt x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have hℓℓ3 : ℓ ≤ ℓ ^ 3 := by
    have h1 : ℓ ≤ ℓ * ℓ := le_mul_of_one_le_right hℓ0.le hℓ1
    have h2 : ℓ * ℓ ≤ ℓ * ℓ * ℓ := le_mul_of_one_le_right (mul_pos hℓ0 hℓ0).le hℓ1
    calc ℓ ≤ ℓ * ℓ * ℓ := h1.trans h2
      _ = ℓ ^ 3 := by ring
  have hF1a : (Q : ℝ) * Real.sqrt x ≤ (x : ℝ) / ℓ ^ A := by
    have := mul_le_mul_of_nonneg_left hℓ3 hQsx0
    linarith
  have hF1b : (Q : ℝ) * Real.sqrt x * ℓ ≤ (x : ℝ) / ℓ ^ A := by
    have := mul_le_mul_of_nonneg_left hℓℓ3 hQsx0
    linarith
  have hF2 : ℓ ^ 5 * x / ℓ ^ C = (x : ℝ) / ℓ ^ A := by
    rw [hpowC, div_eq_div_iff (mul_pos hAp (pow_pos hℓ0 5)).ne' hAp.ne']
    ring
  have hsu : Real.sqrt u = Real.exp (Real.sqrt ℓ / 2) := by rw [hudef]; exact sqrt_exp_eq _
  have hE2 : ℓ ^ C ≤ Real.exp (Real.sqrt ℓ / 2) :=
    rpow_le_exp_sqrt_half C ℓ (by linarith) hℓ0
      (le_sqrt_sqrt_of_pow_four_le C ℓ (by linarith) hℓC)
  have hF3 : ℓ ^ 5 * x / Real.sqrt u ≤ (x : ℝ) / ℓ ^ A := by
    rw [hsu, ← hF2]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hℓ0.le 5) hx0.le) hLp hE2
  have hF4 : ℓ * ℓ ^ C * (K₀ * x / ℓ ^ A') = K₀ * ((x : ℝ) / ℓ ^ A) := by
    have hne1 : ℓ ≠ 0 := hℓ0.ne'
    have hne2 : ℓ ^ A ≠ 0 := hAp.ne'
    have hne3 : ℓ ^ C ≠ 0 := hLp.ne'
    rw [hpowA']
    field_simp
  -- the three groups of terms
  have hc4 : 0 ≤ Real.log 4 + 4 := by linarith
  have hP1 : (Q : ℝ) * ((Real.log 4 + 4) * Real.sqrt x +
      ((Real.log 4 + 4) * u + 3 * (u * u) * ℓ)) ≤
        (2 * (Real.log 4 + 4) + 3) * ((x : ℝ) / ℓ ^ A) := by
    have h1 : (Real.log 4 + 4) * u ≤ (Real.log 4 + 4) * Real.sqrt x :=
      mul_le_mul_of_nonneg_left husx hc4
    have h2 : 3 * (u * u) * ℓ ≤ 3 * Real.sqrt x * ℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huu (by norm_num)) hℓ0.le
    have hin : (Real.log 4 + 4) * Real.sqrt x + ((Real.log 4 + 4) * u + 3 * (u * u) * ℓ) ≤
        2 * (Real.log 4 + 4) * Real.sqrt x + 3 * Real.sqrt x * ℓ := by linarith
    have h3 := mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
    have h4 := mul_le_mul_of_nonneg_left hF1a (by linarith : 0 ≤ 2 * (Real.log 4 + 4))
    have h5 := mul_le_mul_of_nonneg_left hF1b (by norm_num : (0 : ℝ) ≤ 3)
    have e : (Q : ℝ) * (2 * (Real.log 4 + 4) * Real.sqrt x + 3 * Real.sqrt x * ℓ) =
        2 * (Real.log 4 + 4) * ((Q : ℝ) * Real.sqrt x) + 3 * ((Q : ℝ) * Real.sqrt x * ℓ) := by
      ring
    have e2 : (2 * (Real.log 4 + 4) + 3) * ((x : ℝ) / ℓ ^ A) =
        2 * (Real.log 4 + 4) * ((x : ℝ) / ℓ ^ A) + 3 * ((x : ℝ) / ℓ ^ A) := by ring
    rw [e2]
    rw [e] at h3
    exact h3.trans (add_le_add h4 h5)
  have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  have t1 : 0 ≤ ℓ ^ C * (K₀ * x / ℓ ^ A') := mul_nonneg hLp.le hκ0
  have t2 : 0 ≤ 2 * (x : ℝ) / ℓ ^ C := div_nonneg (by positivity) hLp.le
  have t3 : 0 ≤ 2 * (x : ℝ) / Real.sqrt u := div_nonneg (by positivity) hsu0
  have t4 : 0 ≤ 1800 * ℓ ^ 3 * (3 * ℓ) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hℓ0.le 3)) (by linarith)
  set G := ℓ ^ C * (K₀ * x / ℓ ^ A') + 1800 * ℓ ^ 3 * (3 * ℓ) *
    (2 * x / ℓ ^ C + 2 * x / Real.sqrt u + 2 * x / Real.sqrt u) with hGdef
  have hG0 : 0 ≤ G := add_nonneg t1 (mul_nonneg t4 (add_nonneg (add_nonneg t2 t3) t3))
  have hG : ℓ * G ≤ K₀ * ((x : ℝ) / ℓ ^ A) + 32400 * ((x : ℝ) / ℓ ^ A) := by
    have e : ℓ * G = ℓ * ℓ ^ C * (K₀ * x / ℓ ^ A') + 10800 * (ℓ ^ 5 * x / ℓ ^ C) +
        21600 * (ℓ ^ 5 * x / Real.sqrt u) := by
      rw [hGdef]; ring
    rw [e, hF4, hF2]
    linarith
  have hlogQ : 1 + Real.log (Q : ℝ) ≤ 2 * ℓ := by
    rw [hℓdef]; exact one_add_log_le_two_log x Q hQx (by rw [← hℓdef]; exact hℓ1)
  have hP2 : Real.exp 1 * (1 + Real.log (Q : ℝ)) * G ≤
      2 * Real.exp 1 * (K₀ + 32400) * ((x : ℝ) / ℓ ^ A) := by
    calc Real.exp 1 * (1 + Real.log (Q : ℝ)) * G ≤ Real.exp 1 * (2 * ℓ) * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogQ he.le) hG0
      _ = 2 * Real.exp 1 * (ℓ * G) := by ring
      _ ≤ 2 * Real.exp 1 * (K₀ * ((x : ℝ) / ℓ ^ A) + 32400 * ((x : ℝ) / ℓ ^ A)) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by ring
  have hP3 : 1800 * ℓ ^ 3 * (8 * Real.sqrt x) * (3 * Real.exp 1 * Q) ≤
      43200 * Real.exp 1 * ((x : ℝ) / ℓ ^ A) := by
    have e : 1800 * ℓ ^ 3 * (8 * Real.sqrt x) * (3 * Real.exp 1 * Q) =
        43200 * Real.exp 1 * ((Q : ℝ) * Real.sqrt x * ℓ ^ 3) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hF1 (by positivity)
  calc _ ≤ _ := hmain
    _ ≤ (2 * (Real.log 4 + 4) + 3) * ((x : ℝ) / ℓ ^ A) +
          2 * Real.exp 1 * (K₀ + 32400) * ((x : ℝ) / ℓ ^ A) +
          43200 * Real.exp 1 * ((x : ℝ) / ℓ ^ A) := add_le_add (add_le_add hP1 hP2) hP3
    _ = _ := by ring

end Endpoint

end BVAssembly

end

end PsiQ2
