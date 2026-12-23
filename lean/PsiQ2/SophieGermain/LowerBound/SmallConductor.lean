import PsiQ2.SophieGermain.LowerBound.BVAssembly

/-!
# Theorem 26.4 from Corollary 13.4 (Brief 66)

Koukoulopoulos (GSM 203) does not prove Theorem 26.4, the small-conductor
input of the Bombieri–Vinogradov proof (book page 281). His proof sketch says
to open the convolution for `Λ♭`, fix the class of the Möbius variable
modulo `q`, use Corollary 13.4 (book page 135), and leave the details as an
exercise. This module writes out that exercise:

- `corollary13_4_obligation` registers Corollary 13.4, Möbius sums in
  arithmetic progressions with a coprimality condition, as a named
  obligation, exactly as printed or weaker;
- `smallConductorInput_of_corollary13_4` derives the frozen
  `smallConductorInput_obligation` from it;
- `bombieriVinogradov_of_corollary13_4` composes this with Brief 65.

The source extraction is `docs/sg_character_large_sieve.md` §22.1.

**Honesty frame.**
- Everything is **conditional**. `corollary13_4_obligation` is a genuine
  analytic statement the project has not proved. The book proves it from
  Theorem 13.2 and the Siegel–Walfisz theorem (Theorem 12.1), so its
  constants are not effective, and nothing here asserts an effective
  constant.
- `smallConductorInput_obligation` is **reduced, not discharged**. It stays
  registered and frozen.
- This is not the Sophie Germain conjecture and not evidence for it. It
  discharges none of `wellFactorableBV_obligation`, `typeI_obligation`,
  `siegelWalfisz_obligation` or the Chen-chain inputs.
- Writing out a step a textbook leaves as an exercise is not new
  mathematics.
-/

namespace PsiQ2

open Finset

noncomputable section

namespace SmallConductor

section Obligation

/-- **OBLIGATION: Corollary 13.4** — Möbius sums in arithmetic progressions,
with a coprimality condition, at log-power moduli.

*Source anchor*: Koukoulopoulos, GSM 203, Corollary 13.4, book page 135 (PDF
index 145), extracted verbatim in `docs/sg_character_large_sieve.md` §22.1:
"Fix A, C ⩾ 1 and ε ∈ (0, 1/2]. Let x ⩾ 2 and q, m ∈ ℕ with
q ⩽ (log x)^C and ω(m) ⩽ exp{(log x)^{1−ε}}. Then
Σ_{n⩽x, (n,m)=1, n≡a (mod q)} μ(n) ≪_{ε,A,C} x/(log x)^A."

*What it is*: for fixed `A, C ⩾ 1` and `ε ∈ (0, 1/2]`, a constant `K`
depending only on `A`, `C` and `ε`, uniform in `x`, `q`, `a` and `m`, bounds
the Möbius sum over `n ≤ x` in the class `a (mod q)` with `(n, m) = 1`.
There is no condition on `a`: the book's proof reduces a general class to a
reduced one through `d = (a, q)`.

*Why this registration is implied by the printed statement*: it keeps every
side condition of the book (`A, C ⩾ 1`, `0 < ε ≤ 1/2`, `q ⩾ 1`, `m ⩾ 1`,
`q ⩽ (log x)^C`, `ω(m) ⩽ exp{(log x)^{1−ε}}`). It is weaker in three
recorded ways:
- it asks only for natural `x ≥ x₀` where the book has every real `x ⩾ 2`;
- it asks only for natural `a` where the book allows every integer;
- it asks for `0 < K`, which is no loss, since the book's constant can be
  replaced by `max(K, 1)`.

*What consumes it*: `smallConductorInput_of_corollary13_4`, the derivation of
Theorem 26.4, applied with `ε = 1/2`, `m = r` and `a` running over the
classes `b < q`.

*What would discharge it*: the book's chain. Theorem 12.1 (Siegel–Walfisz,
book page 118) verifies hypothesis (13.1) for `f = 1_{(n,dm)=1}·μ·χ`; Theorem
13.2 (book page 134), a mean-value theorem for multiplicative functions,
bounds the twisted Möbius sums; and the character expansion (13.13)
finishes.

*Ineffectivity*: Siegel–Walfisz rests on Siegel's theorem, so the constants
are not effectively computable in the literature, and no effectivity is
asserted here.

**Not proved.** Declared as a `Prop`; the project has not proved it and does
not claim it. -/
def corollary13_4_obligation : Prop :=
  ∀ A C ε : ℝ, 1 ≤ A → 1 ≤ C → 0 < ε → ε ≤ 1 / 2 →
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ q a m : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C → 1 ≤ m →
        (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
          Real.exp ((Real.log x) ^ (1 - ε)) →
        |∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n m),
            (ArithmeticFunction.moebius n : ℝ)| ≤ K * x / (Real.log x) ^ A

end Obligation

attribute [local instance 10] Classical.propDecidable

open Vaughan

section Opening

/-! ## WS2 Opening the convolution (exact algebra) -/

/-- `(1 ∗ Λ_{>U})(1) = 0`, since `Λ(1) = 0`. -/
theorem oneConvTruncMangoldtAbove_one (U : ℝ) : oneConvTruncMangoldtAbove U 1 = 0 := by
  unfold oneConvTruncMangoldtAbove truncMangoldtAbove
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- `Λ♭(1) = 0`. -/
theorem lambdaFlat_one (U V : ℝ) : lambdaFlat U V 1 = 0 := by
  unfold lambdaFlat
  simp [oneConvTruncMangoldtAbove_one]

/-- **The case `r = 0`** — `(n, 0) = 1` only for `n = 1`, and `Λ♭(1) = 0`, so
the restricted sum vanishes. This case lies outside Corollary 13.4's range
(`m ⩾ 1`); the book writes `r ∈ ℕ_{⩽x}`, the frozen obligation allows
`r = 0`. -/
theorem restrictedTwistedSum_lambdaFlat_zero (q y : ℕ) (U V : ℝ)
    (χ : DirichletCharacter ℂ q) :
    restrictedTwistedSum q y (lambdaFlat U V) χ 0 = 0 := by
  unfold restrictedTwistedSum
  apply Finset.sum_eq_zero
  intro n _
  split_ifs with h
  · rw [Nat.coprime_zero_right] at h
    subst h
    rw [lambdaFlat_one, zero_mul]
  · rfl

/-- The restricted sum of `Λ♭` as a twisted sum of the convolution of the two
restricted factors `(1 ∗ Λ_{>U})·1_{(·,r)=1}` and `μ_{>V}·1_{(·,r)=1}`. -/
theorem restrictedTwistedSum_lambdaFlat_eq_conv (q y : ℕ) (U V : ℝ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) :
    restrictedTwistedSum q y (lambdaFlat U V) χ r =
      ∑ n ∈ Finset.range (y + 1),
        dirichletConvC (fun k => oneConvTruncMangoldtAbove U k * coprimeInd r k)
          (fun l => truncMoebiusAbove V l * coprimeInd r l) n * χ (n : ZMod q) := by
  unfold restrictedTwistedSum
  apply Finset.sum_congr rfl
  intro n _
  simp only [dirichletConvC]
  rw [← lambdaFlat_mul_coprime_indicator]
  unfold coprimeInd
  split_ifs <;> simp

/-- **Opening a truncated convolution** — for any `f, g`,
`Σ_{n≤y} (f ∗ g)(n)χ(n) = Σ_{k≤y} f(k)χ(k) Σ_{ℓ≤y/k} g(ℓ)χ(ℓ)`, using the
complete multiplicativity of `χ`. Built on the hyperbola rearrangement
`convC_truncated_eq_double_sum` (Brief 61). -/
theorem sum_range_convC_mul_char (q y : ℕ) (f g : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    ∑ n ∈ Finset.range (y + 1), dirichletConvC f g n * χ (n : ZMod q) =
      ∑ k ∈ Finset.Icc 1 y, f k * χ (k : ZMod q) *
        ∑ l ∈ Finset.Icc 1 (y / k), g l * χ (l : ZMod q) := by
  set f' : ℕ → ℂ := fun k => if k ∈ Finset.Icc 1 y then f k else 0 with hf'
  set g' : ℕ → ℂ := fun l => if l ∈ Finset.Icc 1 y then g l else 0 with hg'
  have hconv : ∀ n ∈ Finset.range (y + 1), dirichletConvC f g n * χ (n : ZMod q) =
      dirichletConvC f' g' n * χ (n : ZMod q) := by
    intro n hn
    have hny : n ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    congr 1
    unfold dirichletConvC
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m ∣ n := Nat.dvd_of_mem_divisors hm
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hm).2
    have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm
    have hmle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hmn
    have hq1 : 1 ≤ n / m := Nat.div_pos hmle hm1
    have hqle : n / m ≤ n := Nat.div_le_self n m
    have h1 : m ∈ Finset.Icc 1 y := Finset.mem_Icc.mpr ⟨hm1, hmle.trans hny⟩
    have h2 : n / m ∈ Finset.Icc 1 y := Finset.mem_Icc.mpr ⟨hq1, hqle.trans hny⟩
    simp only [hf', hg', h1, h2, ite_true]
  rw [Finset.sum_congr rfl hconv]
  rw [convC_truncated_eq_double_sum q y y y f' g' χ
    (fun m hm => by simp only [hf', hm, ite_false])
    (fun n hn => by simp only [hg', hn, ite_false])]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hfilter : Finset.Icc 1 (y / k) = (Finset.Icc 1 y).filter (fun l => k * l ≤ y) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : k * l ≤ y := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hk1).mp h2
      exact ⟨⟨h1, le_trans (by nlinarith) h3⟩, h3⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact h2)⟩
  rw [hfilter, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [hf', hg', hk, hl, ite_true, Nat.cast_mul, map_mul]
  split_ifs <;> ring

/-- **The Möbius part** `M(t) = Σ_{V<ℓ≤t} μ(ℓ)χ(ℓ)1_{(ℓ,r)=1}`. -/
def moebiusPart (q : ℕ) (V : ℝ) (χ : DirichletCharacter ℂ q) (r t : ℕ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 t, (truncMoebiusAbove V l * coprimeInd r l) * χ (l : ZMod q)

/-- **The opened restricted sum** —
`Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1} = Σ_{k≤y} (1∗Λ_{>U})(k)1_{(k,r)=1}χ(k)·M(⌊y/k⌋)`. -/
theorem restrictedTwistedSum_lambdaFlat_eq_sum_moebiusPart (q y : ℕ) (U V : ℝ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) :
    restrictedTwistedSum q y (lambdaFlat U V) χ r =
      ∑ k ∈ Finset.Icc 1 y, (oneConvTruncMangoldtAbove U k * coprimeInd r k) *
        χ (k : ZMod q) * moebiusPart q V χ r (y / k) := by
  rw [restrictedTwistedSum_lambdaFlat_eq_conv, sum_range_convC_mul_char]
  rfl

end Opening

section Classes

/-! ## WS2 Splitting the Möbius part by residue class -/

/-- The Möbius sum `S_b(t) = Σ_{n≤t, n≡b (q), (n,r)=1} μ(n)`, in exactly the
shape of `corollary13_4_obligation`. -/
def moebiusClassSum (q r b t : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 t).filter (fun n => n ≡ b [MOD q] ∧ Nat.Coprime n r),
    (ArithmeticFunction.moebius n : ℝ)

/-- The untruncated prefix `P(t) = Σ_{ℓ≤t} μ(ℓ)χ(ℓ)1_{(ℓ,r)=1}`. -/
def moebiusPrefix (q : ℕ) (χ : DirichletCharacter ℂ q) (r t : ℕ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 t, ((ArithmeticFunction.moebius l : ℂ) * coprimeInd r l) *
    χ (l : ZMod q)

/-- **Fixing the class** — `P(t) = Σ_{b<q} χ(b)·S_b(t)`. Classes with
`(b, q) > 1` carry the weight `χ(b) = 0`; Corollary 13.4 needs no
coprimality of the class anyway. -/
theorem moebiusPrefix_eq_sum_classes (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (r t : ℕ) :
    moebiusPrefix q χ r t =
      ∑ b ∈ Finset.range q, χ (b : ZMod q) * (moebiusClassSum q r b t : ℂ) := by
  unfold moebiusPrefix moebiusClassSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % q) (t := Finset.range q)
    (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (NeZero.pos q)))]
  apply Finset.sum_congr rfl
  intro b hb
  have hbq : b < q := Finset.mem_range.mp hb
  push_cast
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have hiff : n % q = b ↔ n ≡ b [MOD q] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hbq]
  by_cases hnb : n % q = b
  · have hmod : n ≡ b [MOD q] := hiff.mp hnb
    have hχ : χ (n : ZMod q) = χ (b : ZMod q) := by
      rw [← hnb, ZMod.natCast_mod]
    by_cases hc : Nat.Coprime n r
    · simp only [hnb, hmod, true_and, ite_true, coprimeInd, hχ]
      split_ifs
      ring
    · simp only [hnb, hmod, hc, and_false, ite_true, ite_false, coprimeInd]
      ring
  · have hmod : ¬ n ≡ b [MOD q] := fun h => hnb (hiff.mpr h)
    simp only [hnb, hmod, false_and, ite_false]

/-- Below `⌊V⌋₊` the Möbius part vanishes. -/
theorem moebiusPart_eq_zero (q : ℕ) (V : ℝ) (hV : 0 ≤ V) (χ : DirichletCharacter ℂ q)
    (r t : ℕ) (ht : t ≤ ⌊V⌋₊) : moebiusPart q V χ r t = 0 := by
  unfold moebiusPart
  apply Finset.sum_eq_zero
  intro l hl
  have hlt : l ≤ ⌊V⌋₊ := (Finset.mem_Icc.mp hl).2.trans ht
  have hlV : (l : ℝ) ≤ V := ((Nat.cast_le.mpr hlt).trans (Nat.floor_le hV))
  unfold truncMoebiusAbove
  simp [not_lt.mpr hlV]

/-- `Icc 1 t = Ioc 0 t` on `ℕ`. -/
theorem Icc_one_eq_Ioc_zero (t : ℕ) : Finset.Icc 1 t = Finset.Ioc 0 t := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Above `⌊V⌋₊`: `M(t) = P(t) − P(⌊V⌋₊)`, since for natural `ℓ` and
`V ⩾ 0`, `ℓ > V` exactly when `ℓ > ⌊V⌋₊`. -/
theorem moebiusPart_eq_sub (q : ℕ) (V : ℝ) (hV : 0 ≤ V) (χ : DirichletCharacter ℂ q)
    (r t : ℕ) (ht : ⌊V⌋₊ ≤ t) :
    moebiusPart q V χ r t = moebiusPrefix q χ r t - moebiusPrefix q χ r ⌊V⌋₊ := by
  unfold moebiusPart moebiusPrefix
  rw [Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊V⌋₊) ht,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊V⌋₊) ht]
  have h0 : ∑ l ∈ Finset.Ioc 0 ⌊V⌋₊, (truncMoebiusAbove V l * coprimeInd r l) *
      χ (l : ZMod q) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hlV : (l : ℝ) ≤ V :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl).2).trans (Nat.floor_le hV)
    unfold truncMoebiusAbove
    simp [not_lt.mpr hlV]
  have h1 : ∑ l ∈ Finset.Ioc ⌊V⌋₊ t, (truncMoebiusAbove V l * coprimeInd r l) *
      χ (l : ZMod q) = ∑ l ∈ Finset.Ioc ⌊V⌋₊ t,
        ((ArithmeticFunction.moebius l : ℂ) * coprimeInd r l) * χ (l : ZMod q) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hVl : V < (l : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hl).1
    unfold truncMoebiusAbove
    simp [hVl]
  rw [h0, h1]
  ring

/-- `‖P(t) − P(v)‖ ≤ Σ_{b<q} (|S_b(t)| + |S_b(v)|)`. -/
theorem norm_moebiusPrefix_sub_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (r t v : ℕ) :
    ‖moebiusPrefix q χ r t - moebiusPrefix q χ r v‖ ≤
      ∑ b ∈ Finset.range q, (|moebiusClassSum q r b t| + |moebiusClassSum q r b v|) := by
  rw [moebiusPrefix_eq_sum_classes, moebiusPrefix_eq_sum_classes, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_sub, norm_mul]
  have hχ : ‖χ (b : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hd : ‖(moebiusClassSum q r b t : ℂ) - (moebiusClassSum q r b v : ℂ)‖ ≤
      |moebiusClassSum q r b t| + |moebiusClassSum q r b v| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sub _ _
  calc ‖χ (b : ZMod q)‖ * ‖(moebiusClassSum q r b t : ℂ) - (moebiusClassSum q r b v : ℂ)‖
      ≤ 1 * (|moebiusClassSum q r b t| + |moebiusClassSum q r b v|) :=
        mul_le_mul hχ hd (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end Classes

end SmallConductor

end

end PsiQ2
