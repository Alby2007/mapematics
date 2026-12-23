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

section Eventual

/-! ## WS2 Eventual inequalities, each with an explicit threshold -/

/-- `2^{ω(m)} ≤ m` for `m ⩾ 1`: the product of the distinct prime factors
divides `m`, and each factor is at least 2. -/
theorem two_pow_cardDistinctFactors_le (m : ℕ) (hm : 1 ≤ m) :
    2 ^ ArithmeticFunction.cardDistinctFactors m ≤ m := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- `ω(m) ≤ 2 log x` for `1 ≤ m ≤ x`. -/
theorem cardDistinctFactors_le_two_log (m x : ℕ) (hm : 1 ≤ m) (hmx : m ≤ x) :
    (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ 2 * Real.log x := by
  have h1 : (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors m ≤ m := by
    exact_mod_cast two_pow_cardDistinctFactors_le m hm
  have h2 : (ArithmeticFunction.cardDistinctFactors m : ℝ) * Real.log 2 ≤ Real.log m := by
    have h := Real.log_le_log (pow_pos two_pos _) h1
    rwa [Real.log_pow] at h
  have h3 : Real.log m ≤ Real.log x := TypeI.log_natCast_le_log_natCast hmx
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hω : 0 ≤ (ArithmeticFunction.cardDistinctFactors m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The modulus cap moves scale: if `L ≤ 4ℓ²` and `4^C ≤ ℓ`, then
`L^C ≤ ℓ^{2C+1}`. -/
theorem rpow_le_rpow_two_mul_add_one (L ls C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hls : 0 < ls)
    (hLls : L ≤ 4 * ls ^ 2) (h4 : (4 : ℝ) ^ C ≤ ls) :
    L ^ C ≤ ls ^ (2 * C + 1) := by
  calc L ^ C ≤ (4 * ls ^ 2) ^ C := Real.rpow_le_rpow hL hLls hC
    _ = (4 : ℝ) ^ C * ls ^ (2 * C) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hls.le]
        norm_num
    _ ≤ ls * ls ^ (2 * C) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hls.le _)
    _ = ls ^ (2 * C + 1) := by
        rw [Real.rpow_add hls, Real.rpow_one]
        ring

/-- **Eventual inequality** (threshold `ℓ ⩾ 32⁴`) — `2L ≤ e^{√ℓ}` when
`L ≤ 4ℓ²`. With `ℓ = log s`, this is the condition
`ω(r) ≤ exp{(log s)^{1/2}}` of Corollary 13.4 at `ε = 1/2`. -/
theorem two_mul_le_exp_sqrt (L ls : ℝ) (hLls : L ≤ 4 * ls ^ 2) (h32 : (32 : ℝ) ^ 4 ≤ ls) :
    2 * L ≤ Real.exp (Real.sqrt ls) := by
  have hls : 0 < ls := lt_of_lt_of_le (by norm_num) h32
  have h3 : 3 ≤ ls := le_trans (by norm_num) h32
  have hq := BVAssembly.rpow_le_exp_sqrt_half 4 ls (by norm_num) hls
    (BVAssembly.le_sqrt_sqrt_of_pow_four_le 4 ls (by norm_num) (by norm_num; linarith))
  rw [show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hq
  have h8a : 8 ≤ ls ^ 2 := by nlinarith
  have h8 : 8 * ls ^ 2 ≤ ls ^ 4 := by nlinarith [sq_nonneg ls]
  have hexp : Real.exp (Real.sqrt ls / 2) ≤ Real.exp (Real.sqrt ls) :=
    Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg ls])
  linarith

/-- The saving moves scale: if `√L/2 ≤ ℓ` then
`L^{A+C+2} ≤ 2^{2(A+C+2)} ℓ^{2(A+C+2)}`. -/
theorem rpow_le_two_rpow_mul_rpow (L ls A C : ℝ) (hL : 0 ≤ L) (hls : Real.sqrt L / 2 ≤ ls)
    (hAC : 0 ≤ A + C + 2) :
    L ^ (A + C + 2) ≤ 2 ^ (2 * (A + C + 2)) * ls ^ (2 * (A + C + 2)) := by
  have h0 : 0 ≤ Real.sqrt L / 2 := by positivity
  have h1 : (Real.sqrt L / 2) ^ (2 * (A + C + 2)) ≤ ls ^ (2 * (A + C + 2)) :=
    Real.rpow_le_rpow h0 hls (by linarith)
  have h2 : (Real.sqrt L / 2) ^ (2 * (A + C + 2)) =
      L ^ (A + C + 2) / 2 ^ (2 * (A + C + 2)) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hL, show (1 : ℝ) / 2 * (2 * (A + C + 2)) = A + C + 2 by ring]
  rw [h2, div_le_iff₀ (by positivity)] at h1
  rw [mul_comm]
  exact h1

/-- **Eventual inequality** (threshold `log x ⩾ 4`) — for
`V ⩾ e^{√log x}`, `⌊V⌋₊ ⩾ e^{√(log x)/2}`. -/
theorem exp_half_le_floor (L V : ℝ) (hL : 4 ≤ L) (hV : Real.exp (Real.sqrt L) ≤ V) :
    Real.exp (Real.sqrt L / 2) ≤ (⌊V⌋₊ : ℝ) := by
  have hsq : 2 ≤ Real.sqrt L := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt hL
  have he2 : 2 ≤ Real.exp (Real.sqrt L / 2) := by
    have := Real.add_one_le_exp (Real.sqrt L / 2)
    linarith
  have hee : Real.exp (Real.sqrt L) =
      Real.exp (Real.sqrt L / 2) * Real.exp (Real.sqrt L / 2) := by
    rw [← Real.exp_add, add_halves]
  have hfl := Nat.lt_floor_add_one V
  nlinarith

end Eventual

section OneScale

/-! ## WS2 One scale: Corollary 13.4 at `x = s` -/

/-- **One scale** — at every natural scale `s ⩾ e^{√L/2}`, where `L = log x`
is past the threshold `W ≤ √L/2` with `W = max(4^C, 32⁴, x₁)`,
Corollary 13.4 (at exponent `2(A+C+2)`, modulus exponent `2C+1` and
`ε = 1/2`) bounds the class sum:
`|S_b(s)| ≤ K₁·2^{2(A+C+2)}·s/L^{A+C+2}`. The modulus cap, the `ω(r)`
condition and `s ⩾ x₁` are each checked at scale `s`. -/
theorem abs_moebiusClassSum_le (L A C K₁ : ℝ) (x₁ q r b s : ℕ)
    (hcor : ∀ x : ℕ, x₁ ≤ x → ∀ q a m : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ (2 * C + 1) → 1 ≤ m →
      (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ Real.exp (Real.log x ^ ((1 : ℝ) - 1 / 2)) →
      |∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n m),
          (ArithmeticFunction.moebius n : ℝ)| ≤ K₁ * x / Real.log x ^ (2 * (A + C + 2)))
    (hK₁ : 0 < K₁) (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : 0 < L)
    (hW : max (max ((4 : ℝ) ^ C) (32 ^ 4)) (x₁ : ℝ) ≤ Real.sqrt L / 2)
    (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ L ^ C) (hr1 : 1 ≤ r)
    (hrL : (ArithmeticFunction.cardDistinctFactors r : ℝ) ≤ 2 * L)
    (hs : Real.exp (Real.sqrt L / 2) ≤ s) :
    |moebiusClassSum q r b s| ≤ K₁ * 2 ^ (2 * (A + C + 2)) * s / L ^ (A + C + 2) := by
  have hW4 : (4 : ℝ) ^ C ≤ Real.sqrt L / 2 := le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) hW
  have hW32 : (32 : ℝ) ^ 4 ≤ Real.sqrt L / 2 := le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) hW
  have hWx : (x₁ : ℝ) ≤ Real.sqrt L / 2 := le_trans (le_max_right _ _) hW
  have hs0 : (0 : ℝ) < s := (Real.exp_pos _).trans_le hs
  have hls : Real.sqrt L / 2 ≤ Real.log s := (Real.le_log_iff_exp_le hs0).mpr hs
  have hlspos : 0 < Real.log s := lt_of_lt_of_le (by norm_num) (hW32.trans hls)
  have hsx1 : x₁ ≤ s := by
    have h1 := Real.add_one_le_exp (Real.sqrt L / 2)
    have h2 : (x₁ : ℝ) ≤ s := by linarith
    exact_mod_cast h2
  have hLls : L ≤ 4 * Real.log s ^ 2 := by
    have hsq := Real.mul_self_sqrt hL.le
    nlinarith [Real.sqrt_nonneg L]
  have hq' := rpow_le_rpow_two_mul_add_one L (Real.log s) C hL.le (by linarith) hlspos hLls
    (hW4.trans hls)
  have hω : (ArithmeticFunction.cardDistinctFactors r : ℝ) ≤
      Real.exp (Real.log s ^ ((1 : ℝ) - 1 / 2)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact hrL.trans (two_mul_le_exp_sqrt L (Real.log s) hLls (hW32.trans hls))
  have hb := hcor s hsx1 q b r hq1 (hqL.trans hq') hr1 hω
  unfold moebiusClassSum
  refine hb.trans ?_
  have hP : 0 < Real.log s ^ (2 * (A + C + 2)) := Real.rpow_pos_of_pos hlspos _
  have hLp : 0 < L ^ (A + C + 2) := Real.rpow_pos_of_pos hL _
  have hE := rpow_le_two_rpow_mul_rpow L (Real.log s) A C hL.le hls (by linarith)
  rw [div_le_div_iff₀ hP hLp]
  have hKs : 0 ≤ K₁ * s := mul_nonneg hK₁.le hs0.le
  calc K₁ * s * L ^ (A + C + 2)
      ≤ K₁ * s * (2 ^ (2 * (A + C + 2)) * Real.log s ^ (2 * (A + C + 2))) :=
        mul_le_mul_of_nonneg_left hE hKs
    _ = K₁ * 2 ^ (2 * (A + C + 2)) * s * Real.log s ^ (2 * (A + C + 2)) := by ring

/-- **The Möbius part, at every length** — if every class sum at a scale
`s ⩾ ⌊V⌋₊` is at most `D·s`, and `q ≤ Qb`, then `‖M(t)‖ ≤ 2·Qb·D·t`. -/
theorem norm_moebiusPart_le (q : ℕ) [NeZero q] (V : ℝ) (hV : 0 ≤ V)
    (χ : DirichletCharacter ℂ q) (r : ℕ) (Qb D : ℝ) (hD : 0 ≤ D) (hQb : (q : ℝ) ≤ Qb)
    (hS : ∀ b s : ℕ, ⌊V⌋₊ ≤ s → |moebiusClassSum q r b s| ≤ D * s) (t : ℕ) :
    ‖moebiusPart q V χ r t‖ ≤ 2 * Qb * D * t := by
  have hQb0 : 0 ≤ Qb := (Nat.cast_nonneg q).trans hQb
  by_cases ht : t ≤ ⌊V⌋₊
  · rw [moebiusPart_eq_zero q V hV χ r t ht, norm_zero]
    positivity
  · have ht' : ⌊V⌋₊ ≤ t := (not_le.mp ht).le
    rw [moebiusPart_eq_sub q V hV χ r t ht']
    refine (norm_moebiusPrefix_sub_le q χ r t ⌊V⌋₊).trans ?_
    have hvt : (⌊V⌋₊ : ℝ) ≤ t := by exact_mod_cast ht'
    have hterm : ∀ b ∈ Finset.range q,
        |moebiusClassSum q r b t| + |moebiusClassSum q r b ⌊V⌋₊| ≤ 2 * D * t := by
      intro b _
      have h1 := hS b t ht'
      have h2 := hS b ⌊V⌋₊ le_rfl
      have h3 := mul_le_mul_of_nonneg_left hvt hD
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_right hQb
      (by positivity : (0 : ℝ) ≤ 2 * D * t)
    linarith

end OneScale

section Assembly

/-! ## WS2 Assembly of the bound -/

/-- `‖1_{(k,r)=1}‖ ≤ 1`. -/
theorem norm_coprimeInd_le (r k : ℕ) : ‖coprimeInd r k‖ ≤ 1 := by
  unfold coprimeInd
  split_ifs <;> simp

/-- `Σ_{k≤y} 1/k ≤ 1 + log x` for `y ≤ x`. -/
theorem sum_Icc_inv_le_one_add_log (y x : ℕ) (hyx : y ≤ x) :
    ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / k ≤ 1 + Real.log x := by
  have h : (harmonic y : ℝ) = ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / k := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← h]
  have h1 := harmonic_le_one_add_log y
  have h2 := TypeI.log_natCast_le_log_natCast hyx
  linarith

/-- **The restricted sum at one `y`** — if `‖M(t)‖ ≤ E·t` for every `t`, then
for `y ≤ x`,
`‖Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1}‖ ≤ E·log x·x·(1 + log x)`, using
`‖(1 ∗ Λ_{>U})(k)‖ ≤ log k` (Brief 63) and `⌊y/k⌋ ≤ y/k`. -/
theorem norm_restrictedTwistedSum_lambdaFlat_le (q y x : ℕ) (U V : ℝ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) (E : ℝ) (hE : 0 ≤ E) (hyx : y ≤ x)
    (hM : ∀ t : ℕ, ‖moebiusPart q V χ r t‖ ≤ E * t) :
    ‖restrictedTwistedSum q y (lambdaFlat U V) χ r‖ ≤
      E * Real.log x * x * (1 + Real.log x) := by
  rw [restrictedTwistedSum_lambdaFlat_eq_sum_moebiusPart]
  have hlogx : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hterm : ∀ k ∈ Finset.Icc 1 y,
      ‖(oneConvTruncMangoldtAbove U k * coprimeInd r k) * χ (k : ZMod q) *
          moebiusPart q V χ r (y / k)‖ ≤ (E * Real.log x * y) * ((1 : ℝ) / k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hky : k ≤ y := (Finset.mem_Icc.mp hk).2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : ‖oneConvTruncMangoldtAbove U k‖ ≤ Real.log x :=
      (oneConvTruncMangoldtAbove_norm_le_log U hk1).trans
        (TypeI.log_natCast_le_log_natCast (hky.trans hyx))
    have h2 := norm_coprimeInd_le r k
    have h3 : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h4 : ‖moebiusPart q V χ r (y / k)‖ ≤ E * ((y : ℝ) / k) :=
      (hM (y / k)).trans (mul_le_mul_of_nonneg_left Nat.cast_div_le hE)
    have h12 : ‖oneConvTruncMangoldtAbove U k‖ * ‖coprimeInd r k‖ ≤ Real.log x * 1 :=
      mul_le_mul h1 h2 (norm_nonneg _) hlogx
    have h123 : ‖oneConvTruncMangoldtAbove U k‖ * ‖coprimeInd r k‖ * ‖χ (k : ZMod q)‖ ≤
        Real.log x * 1 * 1 :=
      mul_le_mul h12 h3 (norm_nonneg _) (by linarith)
    calc ‖(oneConvTruncMangoldtAbove U k * coprimeInd r k) * χ (k : ZMod q) *
            moebiusPart q V χ r (y / k)‖
        = ‖oneConvTruncMangoldtAbove U k‖ * ‖coprimeInd r k‖ * ‖χ (k : ZMod q)‖ *
            ‖moebiusPart q V χ r (y / k)‖ := by rw [norm_mul, norm_mul, norm_mul]
      _ ≤ Real.log x * 1 * 1 * (E * ((y : ℝ) / k)) :=
          mul_le_mul h123 h4 (norm_nonneg _) (by linarith)
      _ = (E * Real.log x * y) * ((1 : ℝ) / k) := by
          field_simp
  have hEy : 0 ≤ E * Real.log x * y := by positivity
  calc _ ≤ ∑ k ∈ Finset.Icc 1 y, ‖(oneConvTruncMangoldtAbove U k * coprimeInd r k) *
          χ (k : ZMod q) * moebiusPart q V χ r (y / k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 y, (E * Real.log x * y) * ((1 : ℝ) / k) :=
        Finset.sum_le_sum hterm
    _ = (E * Real.log x * y) * ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / k := by rw [Finset.mul_sum]
    _ ≤ (E * Real.log x * y) * (1 + Real.log x) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log y x hyx) hEy
    _ ≤ E * Real.log x * x * (1 + Real.log x) := by
        have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
        have hEl : 0 ≤ E * Real.log x := mul_nonneg hE hlogx
        have h1 : 0 ≤ 1 + Real.log x := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyx' hEl) h1

/-- A bound for every `y ≤ x` bounds the windowed maximum. -/
theorem windowedMaxRestricted_le_of_forall (q x : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ y : ℕ, y ≤ x → ‖restrictedTwistedSum q y c χ r‖ ≤ B) :
    windowedMaxRestricted q x c χ r ≤ B := by
  unfold windowedMaxRestricted
  have hsup : ((Finset.range (x + 1)).filter (fun y : ℕ => Real.sqrt (x : ℝ) ≤ (y : ℝ))).sup
      (fun y => ‖restrictedTwistedSum q y c χ r‖₊) ≤ B.toNNReal := by
    apply Finset.sup_le
    intro y hy
    have hyx : y ≤ x :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB]
    exact h y hyx
  have h2 := NNReal.coe_le_coe.mpr hsup
  rwa [Real.coe_toNNReal _ hB] at h2

end Assembly

section Endpoint

/-! ## WS2 First endpoint: Theorem 26.4 from Corollary 13.4 -/

/-- **Theorem 26.4 from Corollary 13.4.** The frozen
`smallConductorInput_obligation` (Koukoulopoulos' Theorem 26.4, book page
281), proved as stated from `corollary13_4_obligation`. The constant is
uniform over `U`, `V`, `q`, `χ` and `r`.

**Conditional.** The hypothesis is Corollary 13.4, which the book proves from
Theorem 13.2 and the Siegel–Walfisz theorem and which the project has not
proved. Its constants are not effective, so neither is the constant here.
`smallConductorInput_obligation` is reduced, not discharged.

**Route.** The book's sketch, the modification of the second part of the
proof of Theorem 24.3 (book page 254):
- open `Λ♭ = (1 ∗ Λ_{>U}) ∗ μ_{>V}` with the Möbius variable innermost;
- split the Möbius sum by the class `b (mod q)`, which `χ(kℓ) = χ(k)χ(ℓ)`
  allows directly;
- apply Corollary 13.4 at the scales `⌊y/k⌋` and `⌊V⌋₊`, with exponent
  `2(A+C+2)`, modulus exponent `2C+1`, `ε = 1/2` and `m = r`;
- sum over the `q ≤ (log x)^C` classes and over `k ≤ y` with
  `|(1 ∗ Λ_{>U})(k)| ≤ log k`.

The case `r = 0` is separate: the sum vanishes. Constant:
`K = 4·K₁·2^{2(A+C+2)}`, with `K₁` from Corollary 13.4. Threshold:
`log x ≥ 4W²`, with `W = max(4^C, 32⁴, x₁)`.

Not the Sophie Germain conjecture and not evidence for it. -/
theorem smallConductorInput_of_corollary13_4 (h : corollary13_4_obligation) :
    smallConductorInput_obligation := by
  intro A C hA hC
  obtain ⟨K₁, hK₁, x₁, hx₁⟩ := h (2 * (A + C + 2)) (2 * C + 1) (1 / 2) (by linarith)
    (by linarith) (by norm_num) le_rfl
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = max (max ((4 : ℝ) ^ C) (32 ^ 4)) (x₁ : ℝ) := ⟨_, rfl⟩
  have h2E : (0 : ℝ) < 2 ^ (2 * (A + C + 2)) := by positivity
  refine ⟨4 * K₁ * 2 ^ (2 * (A + C + 2)), mul_pos (mul_pos (by norm_num) hK₁) h2E,
    ⌈Real.exp (4 * W ^ 2)⌉₊, ?_⟩
  intro x hx U V _hU _hUx hV _hVx q hq1 hqC χ r hrx
  have hW32 : (32 : ℝ) ^ 4 ≤ W := by
    rw [hWdef]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hW1 : 1 ≤ W := le_trans (by norm_num) hW32
  have hxe : Real.exp (4 * W ^ 2) ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := (Real.exp_pos _).trans_le hxe
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (x : ℝ) := ⟨_, rfl⟩
  have hLW : 4 * W ^ 2 ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le hx0).mpr hxe
  have hL4 : 4 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hsqL : W ≤ Real.sqrt L / 2 := by
    have h2W : 2 * W ≤ Real.sqrt L := by
      have hs : Real.sqrt ((2 * W) ^ 2) = 2 * W := Real.sqrt_sq (by linarith)
      rw [← hs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  rw [← hLdef] at hV hqC
  rw [← hLdef]
  have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hV
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLC : 0 < L ^ C := Real.rpow_pos_of_pos hL0 C
  have hBnn : 0 ≤ 4 * K₁ * 2 ^ (2 * (A + C + 2)) * x / L ^ A :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₁.le) h2E.le) hx0.le)
      hLA.le
  apply windowedMaxRestricted_le_of_forall q x (lambdaFlat U V) χ r _ hBnn
  intro y hyx
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · subst hr0
    rw [restrictedTwistedSum_lambdaFlat_zero, norm_zero]
    exact hBnn
  have : NeZero q := ⟨by omega⟩
  have hrL : (ArithmeticFunction.cardDistinctFactors r : ℝ) ≤ 2 * L := by
    rw [hLdef]
    exact cardDistinctFactors_le_two_log r x hr1 hrx
  have hpow : L ^ (A + C + 2) = L ^ A * L ^ C * L ^ 2 := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = K₁ * 2 ^ (2 * (A + C + 2)) / (L ^ A * L ^ C * L ^ 2) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    exact div_nonneg (mul_nonneg hK₁.le h2E.le)
      (mul_nonneg (mul_nonneg hLA.le hLC.le) (pow_nonneg hL0.le 2))
  have hS : ∀ b s : ℕ, ⌊V⌋₊ ≤ s → |moebiusClassSum q r b s| ≤ D * s := by
    intro b s hs
    have hes : Real.exp (Real.sqrt L / 2) ≤ s :=
      (exp_half_le_floor L V hL4 hV).trans (by exact_mod_cast hs)
    have hb := abs_moebiusClassSum_le L A C K₁ x₁ q r b s hx₁ hK₁ (by linarith) hC hL0
      (by rw [← hWdef]; exact hsqL) hq1 hqC hr1 hrL hes
    rw [hpow] at hb
    calc |moebiusClassSum q r b s|
        ≤ K₁ * 2 ^ (2 * (A + C + 2)) * s / (L ^ A * L ^ C * L ^ 2) := hb
      _ = D * s := by
          rw [hDdef]
          ring
  have hE0 : 0 ≤ 2 * L ^ C * D := mul_nonneg (mul_nonneg (by norm_num) hLC.le) hD0
  have hM : ∀ t : ℕ, ‖moebiusPart q V χ r t‖ ≤ (2 * L ^ C * D) * t := fun t =>
    norm_moebiusPart_le q V hV0 χ r (L ^ C) D hD0 hqC hS t
  have hmain := norm_restrictedTwistedSum_lambdaFlat_le q y x U V χ r _ hE0 hyx hM
  rw [← hLdef] at hmain
  have hne1 : L ≠ 0 := hL0.ne'
  have hne2 : L ^ A ≠ 0 := hLA.ne'
  have hne3 : L ^ C ≠ 0 := hLC.ne'
  have hfac : 0 ≤ 2 * L ^ C * D * L * x := mul_nonneg (mul_nonneg hE0 hL0.le) hx0.le
  calc _ ≤ 2 * L ^ C * D * L * x * (1 + L) := hmain
    _ ≤ 2 * L ^ C * D * L * x * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hfac
    _ = 4 * K₁ * 2 ^ (2 * (A + C + 2)) * x / L ^ A := by
        rw [hDdef]
        field_simp
        ring

end Endpoint

section Composition

open TypeI

/-! ## WS3 Composition with Brief 65 -/

/-- **Bombieri–Vinogradov for `Λ`, conditional on Corollary 13.4.**
`bombieriVinogradov_of_smallConductorInput` (Brief 65) composed with
`smallConductorInput_of_corollary13_4`.

**Conditional.** The one hypothesis is `corollary13_4_obligation`: the
book's Corollary 13.4 (book page 135), Möbius sums in arithmetic progressions
with a coprimality condition at log-power moduli. The book proves it from
Theorem 13.2 and the Siegel–Walfisz theorem (Theorem 12.1); the project has
not proved it. Its constants are not effective, and nothing here asserts an
effective constant. `smallConductorInput_obligation` occurs only as a
statement that is proved, never as an assumption.

**What this is and is not.**
- Given the hypothesis, it is a statement about the distribution of primes
  in progressions on average. Without it, nothing about primes in
  progressions is proved.
- It is not the Sophie Germain conjecture and not evidence for it.
- It does not discharge `wellFactorableBV_obligation`, `typeI_obligation`,
  `siegelWalfisz_obligation` or any Chen-chain input.
- The Brun survivor lower bound remains the project's only unconditional
  lower-bound result.
- Writing out the step the textbook leaves as an exercise is not new
  mathematics. -/
theorem bombieriVinogradov_of_corollary13_4
    (h : corollary13_4_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A :=
  BVAssembly.bombieriVinogradov_of_smallConductorInput (smallConductorInput_of_corollary13_4 h)

end Composition

end SmallConductor

end

end PsiQ2
