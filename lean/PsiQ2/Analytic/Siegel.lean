import PsiQ2.Analytic.PerronShift
import Mathlib.Analysis.MellinInversion

/-!
# Siegel's theorem by Goldfeld's argument (Brief 89, Stage S)

Koukoulopoulos, GSM 203, Theorems 12.9–12.10 (pp. 125–127), by Goldfeld's argument (p. 126), in
the form derived in §46.0 of `docs/sg_character_large_sieve.md`: the weight `(1 − u)₊⁵`, the
shift to `Re s = −1/2`, no Theorem 12.8 and no Pólya–Vinogradov.

* WS1 (positivity): `goldF χ χ₁ = 1 ∗ χ ∗ χ₁ ∗ χχ₁` is multiplicative, `goldF χ χ₁ 1 = 1`,
  `0 ≤ goldF χ χ₁ n` for real `χ`, `χ₁` (`goldF_nonneg`), and its L-series is
  `ζ(s) L(s, χ) L(s, χ₁) L(s, χχ₁)` on `Re s > 1` (`LSeries_goldF`), with `χχ₁` the product of
  the lifts to modulus `q q₁` (`liftMul`).

**The constant of Siegel's theorem is ineffective** (it depends on a hypothetical exceptional
character, about which nothing is known). Everything in this file is unconditional.
-/

open Complex ArithmeticFunction DirichletCharacter Finset
open scoped ComplexOrder LSeries.notation ArithmeticFunction.zeta Interval

namespace PsiQ2

/-! ### WS1: the arithmetic function `f = 1 ∗ χ ∗ χ₁ ∗ χχ₁` -/

/-- A Dirichlet character as an arithmetic function (value `0` at `0`). -/
noncomputable def charAF {q : ℕ} (χ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => χ n)

theorem charAF_apply {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n ≠ 0) :
    charAF χ n = χ n := by
  simp [charAF, toArithmeticFunction, hn]

theorem charAF_isMultiplicative {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (charAF χ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [charAF_apply χ one_ne_zero]; simp, fun {m n} hm hn _ => ?_⟩
  rw [charAF_apply χ (mul_ne_zero hm hn), charAF_apply χ hm, charAF_apply χ hn, Nat.cast_mul,
    map_mul]

/-- **Goldfeld's function** `f = 1 ∗ χ ∗ χ₁ ∗ χχ₁`, with `χχ₁` the pointwise product. -/
noncomputable def goldF {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    ArithmeticFunction ℂ :=
  (ζ : ArithmeticFunction ℂ) * charAF χ * charAF χ₁ * (charAF χ).pmul (charAF χ₁)

theorem goldF_isMultiplicative {q q₁ : ℕ} (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) : (goldF χ χ₁).IsMultiplicative :=
  ((isMultiplicative_zeta.natCast.mul (charAF_isMultiplicative χ)).mul
    (charAF_isMultiplicative χ₁)).mul
    ((charAF_isMultiplicative χ).pmul (charAF_isMultiplicative χ₁))

/-- **`f(1) = 1`.** -/
theorem goldF_one {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    goldF χ χ₁ 1 = 1 := (goldF_isMultiplicative χ χ₁).map_one

/-- `c ∗ (d · c) = c · (1 ∗ d)` for `c = charAF χ₁`. -/
theorem charAF_mul_pmul {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (d : ArithmeticFunction ℂ) :
    charAF χ₁ * d.pmul (charAF χ₁) = (charAF χ₁).pmul ((ζ : ArithmeticFunction ℂ) * d) := by
  ext n
  rw [pmul_apply, coe_zeta_mul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => charAF χ₁ a * (d.pmul (charAF χ₁)) b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hi).2
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  have hid : i ∣ n := Nat.dvd_of_mem_divisors hi
  have hni : n / i ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hid)
    (Nat.pos_of_ne_zero hi0)).ne'
  rw [pmul_apply, charAF_apply χ₁ hni, charAF_apply χ₁ hi0, charAF_apply χ₁ hn]
  have hc : χ₁ ((n / i : ℕ) : ZMod q₁) * χ₁ (i : ZMod q₁) = χ₁ (n : ZMod q₁) := by
    rw [← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel hid]
  rw [← hc]; ring

/-- **The first decomposition** `f = (1 ∗ χ) ∗ χ₁·(1 ∗ χ)`. -/
theorem goldF_eq_left {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    goldF χ χ₁ = ((ζ : ArithmeticFunction ℂ) * charAF χ) *
      (charAF χ₁).pmul ((ζ : ArithmeticFunction ℂ) * charAF χ) := by
  rw [← charAF_mul_pmul, goldF]; ring

/-- **The second decomposition** `f = (1 ∗ χ₁) ∗ χ·(1 ∗ χ₁)`. -/
theorem goldF_eq_right {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    goldF χ χ₁ = ((ζ : ArithmeticFunction ℂ) * charAF χ₁) *
      (charAF χ).pmul ((ζ : ArithmeticFunction ℂ) * charAF χ₁) := by
  rw [← charAF_mul_pmul, goldF, pmul_comm]; ring

/-- `(1 ∗ χ)(p^i) = Σ_{j ⩽ i} χ(p)^j`. -/
theorem zeta_mul_charAF_prime_pow {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (i : ℕ) : ((ζ : ArithmeticFunction ℂ) * charAF χ) (p ^ i) =
      ∑ j ∈ range (i + 1), χ (p : ZMod q) ^ j := by
  rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [charAF_apply χ (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow]

/-- `(g ∗ (c · g))(p^m) = Σ_{k ⩽ m} g(p^k) c(p)^{m−k} g(p^{m−k})` for `c = charAF χ₁`. -/
theorem mul_pmul_prime_pow {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (g : ArithmeticFunction ℂ)
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (g * (charAF χ₁).pmul g) (p ^ m) =
      ∑ k ∈ range (m + 1), g (p ^ k) * (χ₁ (p : ZMod q₁) ^ (m - k) * g (p ^ (m - k))) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => g a * ((charAF χ₁).pmul g) b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.pow_div hkm hp.pos, pmul_apply, charAF_apply χ₁ (pow_ne_zero _ hp.ne_zero),
    Nat.cast_pow, map_pow χ₁]

/-- The values of a real character: `0`, `1` or `−1`. -/
theorem real_char_val {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) (a : ZMod q) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases hu : IsUnit a
  · have h1 := congrArg (fun ψ : DirichletCharacter ℂ q => ψ a) h
    simp only [sq, MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply hu] at h1
    rcases mul_self_eq_one_iff.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · exact Or.inl (MulChar.map_nonunit χ hu)

/-- The real partial geometric sums `G(a, i) = Σ_{j ⩽ i} a^j`. -/
noncomputable def geomR (a : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), a ^ j

theorem geomR_neg_one (i : ℕ) : geomR (-1) i = if Even i then 1 else 0 := by
  induction i with
  | zero => simp [geomR]
  | succ i ih =>
    rw [geomR, Finset.sum_range_succ, ← geomR, ih]
    rcases Nat.even_or_odd i with he | ho
    · have ho' : _root_.Odd (i + 1) := Even.add_one he
      have hn : ¬ _root_.Even (i + 1) := Nat.not_even_iff_odd.mpr ho'
      simp only [he, hn, ↓reduceIte, Odd.neg_one_pow ho']
      norm_num
    · have he' : _root_.Even (i + 1) := Odd.add_one ho
      have hn : ¬ _root_.Even i := Nat.not_even_iff_odd.mpr ho
      simp only [he', hn, ↓reduceIte, Even.neg_one_pow he']
      norm_num

theorem geomR_nonneg {a : ℝ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (i : ℕ) : 0 ≤ geomR a i := by
  rcases ha with rfl | rfl | rfl
  · unfold geomR
    exact Finset.sum_nonneg fun j _ => pow_nonneg le_rfl j
  · unfold geomR
    exact Finset.sum_nonneg fun j _ => by rw [one_pow]; exact zero_le_one
  · rw [geomR_neg_one]; split_ifs <;> norm_num

/-- **The local positivity.** `Σ_{k ⩽ m} G(a, k) b^{m−k} G(a, m−k) ⩾ 0` when `b ⩾ 0` or
`a = −1`. -/
theorem local_sum_nonneg {a b : ℝ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hcase : 0 ≤ b ∨ a = -1)
    (m : ℕ) : 0 ≤ ∑ k ∈ range (m + 1), geomR a k * (b ^ (m - k) * geomR a (m - k)) := by
  refine Finset.sum_nonneg fun k _ => ?_
  have h1 := geomR_nonneg ha k
  rcases hcase with hb | rfl
  · exact mul_nonneg h1 (mul_nonneg (pow_nonneg hb _) (geomR_nonneg ha _))
  · rw [geomR_neg_one (m - k)]
    split_ifs with he
    · rw [mul_one]; exact mul_nonneg h1 (he.pow_nonneg b)
    · simp

/-- A complex value of a real character is the cast of a real one in `{0, 1, −1}`. -/
theorem real_char_val_real {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) (a : ZMod q) :
    ∃ r : ℝ, (r = 0 ∨ r = 1 ∨ r = -1) ∧ χ a = r := by
  rcases real_char_val h a with h0 | h1 | h2
  · exact ⟨0, Or.inl rfl, by simp [h0]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by simp [h1]⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by simp [h2]⟩

/-- `(1 ∗ χ)(p^i) = G(χ(p), i)` as a real number. -/
theorem zeta_mul_charAF_eq_geomR {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr : χ (p : ZMod q) = r) (i : ℕ) :
    ((ζ : ArithmeticFunction ℂ) * charAF χ) (p ^ i) = (geomR r i : ℂ) := by
  rw [zeta_mul_charAF_prime_pow χ hp, hr, geomR]; push_cast; rfl

/-- The local value of a decomposition `g ∗ (c · g)` at `p^m`, as a real number. -/
theorem local_value_eq {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    {p : ℕ} (hp : p.Prime) {r r₁ : ℝ} (hr : χ (p : ZMod q) = r) (hr₁ : χ₁ (p : ZMod q₁) = r₁)
    (m : ℕ) :
    (((ζ : ArithmeticFunction ℂ) * charAF χ) *
        (charAF χ₁).pmul ((ζ : ArithmeticFunction ℂ) * charAF χ)) (p ^ m) =
      ((∑ k ∈ range (m + 1), geomR r k * (r₁ ^ (m - k) * geomR r (m - k)) : ℝ) : ℂ) := by
  rw [mul_pmul_prime_pow χ₁ _ hp m]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zeta_mul_charAF_eq_geomR χ hp hr, zeta_mul_charAF_eq_geomR χ hp hr, hr₁]

/-- **Positivity at prime powers.** -/
theorem goldF_prime_pow_nonneg {q q₁ : ℕ} {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) {p : ℕ} (hp : p.Prime)
    (m : ℕ) : 0 ≤ goldF χ χ₁ (p ^ m) := by
  obtain ⟨r, hr3, hr⟩ := real_char_val_real h (p : ZMod q)
  obtain ⟨r₁, hr₁3, hr₁⟩ := real_char_val_real h₁ (p : ZMod q₁)
  by_cases hcase : 0 ≤ r₁ ∨ r = -1
  · rw [goldF_eq_left, local_value_eq χ χ₁ hp hr hr₁]
    exact Complex.zero_le_real.mpr (local_sum_nonneg hr3 hcase m)
  · simp only [not_or, not_le] at hcase
    have hr0 : 0 ≤ r := by
      rcases hr3 with h0 | h1 | h2
      · rw [h0]
      · rw [h1]; norm_num
      · exact absurd h2 hcase.2
    rw [goldF_eq_right, local_value_eq χ₁ χ hp hr₁ hr]
    exact Complex.zero_le_real.mpr (local_sum_nonneg hr₁3 (Or.inl hr0) m)

/-- **WS1: positivity.** For real characters `χ`, `χ₁` (of any moduli), `f(n) ⩾ 0` for every
`n` (in the order of `ℂ`: `f(n)` is a non-negative real number). Unconditional. -/
theorem goldF_nonneg {q q₁ : ℕ} {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁}
    (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) (n : ℕ) : 0 ≤ goldF χ χ₁ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero]
  rw [IsMultiplicative.multiplicative_factorization _ (goldF_isMultiplicative χ χ₁) hn, Finsupp.prod]
  exact Finset.prod_nonneg fun p hp =>
    goldF_prime_pow_nonneg h h₁ (Nat.prime_of_mem_primeFactors (by
      rwa [Nat.support_factorization] at hp)) _

/-- `f(n)` is real and non-negative, without the complex order. -/
theorem goldF_re_nonneg {q q₁ : ℕ} {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁}
    (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) (n : ℕ) :
    0 ≤ (goldF χ χ₁ n).re ∧ (goldF χ χ₁ n).im = 0 := by
  have := goldF_nonneg h h₁ n
  rw [Complex.nonneg_iff] at this
  exact ⟨this.1, this.2.symm⟩

/-! ### WS1: the Dirichlet series -/

/-- The character `χχ₁` mod `q q₁`: the product of the lifts. -/
noncomputable def liftMul {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁) :
    DirichletCharacter ℂ (q * q₁) :=
  changeLevel (dvd_mul_right q q₁) χ * changeLevel (dvd_mul_left q₁ q) χ₁

theorem changeLevel_apply_nat {n m : ℕ} {χ : DirichletCharacter ℂ n} (hm : n ∣ m) (k : ℕ)
    (hk : Nat.Coprime k m) : changeLevel hm χ (k : ZMod m) = χ (k : ZMod n) := by
  have := changeLevel_eq_cast_of_dvd χ hm (ZMod.unitOfCoprime k hk)
  rwa [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hm] at this

/-- `(χχ₁)(n) = χ(n) χ₁(n)` for every natural `n`. -/
theorem liftMul_apply {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    (n : ℕ) : liftMul χ χ₁ (n : ZMod (q * q₁)) = χ (n : ZMod q) * χ₁ (n : ZMod q₁) := by
  rw [liftMul, MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases hc : Nat.Coprime n (q * q₁)
  · rw [changeLevel_apply_nat _ n hc, changeLevel_apply_nat _ n hc]
  · have hnu : ¬ IsUnit (n : ZMod (q * q₁)) := fun h => hc ((ZMod.isUnit_iff_coprime n _).mp h)
    rw [MulChar.map_nonunit _ hnu, zero_mul]
    rw [Nat.coprime_mul_iff_right] at hc
    by_cases h1 : Nat.Coprime n q
    · have h2 : ¬ Nat.Coprime n q₁ := fun h2 => hc ⟨h1, h2⟩
      rw [MulChar.map_nonunit χ₁ (fun h => h2 ((ZMod.isUnit_iff_coprime n _).mp h)), mul_zero]
    · rw [MulChar.map_nonunit χ (fun h => h1 ((ZMod.isUnit_iff_coprime n _).mp h)), zero_mul]

theorem LSeriesSummable_charAF {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(charAF χ) s :=
  (LSeriesSummable_congr s fun {_} hn => charAF_apply χ hn).mpr
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)

theorem LSeries_charAF {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(charAF χ) s = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs]
  exact LSeries_congr (fun {_} hn => charAF_apply χ hn) s

theorem pmul_charAF_eq {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) : (charAF χ).pmul (charAF χ₁) = charAF (liftMul χ χ₁) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [pmul_apply, charAF_apply _ hn, charAF_apply _ hn, charAF_apply _ hn, liftMul_apply]

theorem LSeries_zetaAF {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(ζ : ArithmeticFunction ℂ) s = riemannZeta s := by
  rw [← LSeries_zeta_eq_riemannZeta hs]
  congr 1

theorem LSeriesSummable_zetaAF {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) s := by
  have : ↗(ζ : ArithmeticFunction ℂ) = ↗ζ := by ext n; simp [natCoe_apply]
  rw [this]; exact LSeriesSummable_zeta_iff.mpr hs

/-- **WS1: the Dirichlet series.** For `Re s > 1`,
`Σ f(n) n^{−s} = ζ(s) L(s, χ) L(s, χ₁) L(s, χχ₁)`, with `χχ₁ = liftMul χ χ₁` mod `q q₁`. -/
theorem LSeries_goldF {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(goldF χ χ₁) s =
      riemannZeta s * LFunction χ s * LFunction χ₁ s * LFunction (liftMul χ χ₁) s := by
  have h0 := LSeriesSummable_zetaAF hs
  have h1 := LSeriesSummable_charAF χ hs
  have h2 := LSeriesSummable_charAF χ₁ hs
  have h3 := LSeriesSummable_charAF (liftMul χ χ₁) hs
  rw [goldF, pmul_charAF_eq, LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul h0 h1) h2) h3,
    LSeries_mul' (LSeriesSummable_mul h0 h1) h2, LSeries_mul' h0 h1, LSeries_zetaAF hs,
    LSeries_charAF χ hs, LSeries_charAF χ₁ hs, LSeries_charAF _ hs]

/-- `f` has a summable L-series on `Re s > 1`. -/
theorem LSeriesSummable_goldF {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(goldF χ χ₁) s := by
  rw [goldF, pmul_charAF_eq]
  exact LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_zetaAF hs)
    (LSeriesSummable_charAF χ hs)) (LSeriesSummable_charAF χ₁ hs))
    (LSeriesSummable_charAF _ hs)

/-! ### WS2: the bounds `L(1, ψ) ≪ log q` and `L′ ≪ log² q`, the conversion, realness -/

/-- The continuation split at `N`: head, boundary term and tail. -/
theorem Lps_split {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (N : ℕ) :
    Lps χ s = (∑ m ∈ range N, χ ((m + 1 : ℕ) : ZMod q) * ((m : ℂ) + 1) ^ (-s))
      - charSum χ N * ((N : ℂ) + 1) ^ (-s) + ∑' m, LpsTerm χ (m + N) s := by
  rw [Lps, ← (Lps_summable hχ hs).sum_add_tsum_nat_add N, ← sub_eq_iff_eq_add'.mpr
    (lb_abel_partial χ s N)]

theorem sg_norm_natCpow (m : ℕ) (s : ℂ) :
    ‖((m : ℂ) + 1) ^ (-s)‖ = ((m : ℝ) + 1) ^ (-s.re) := by
  have e : (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

/-- The tail term, with the saving `N^{−σ/2}`. -/
theorem LpsTerm_tail_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ‖LpsTerm χ (m + N) s‖ ≤
      q * ‖s‖ * ((N : ℝ) ^ (-s.re / 2) * ((m : ℝ) + 1) ^ (-(s.re / 2) - 1)) := by
  refine (LpsTerm_norm_le hχ (m + N) s (by linarith)).trans ?_
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (((m + N : ℕ) : ℝ) + 1) := by positivity
  have hsplit : (((m + N : ℕ) : ℝ) + 1) ^ (-s.re - 1) =
      (((m + N : ℕ) : ℝ) + 1) ^ (-s.re / 2) * (((m + N : ℕ) : ℝ) + 1) ^ (-(s.re / 2) - 1) := by
    rw [← Real.rpow_add hpos]; ring_nf
  rw [hsplit]
  have hq : (0 : ℝ) ≤ q * ‖s‖ := by positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hq
  · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by push_cast; linarith [(Nat.cast_nonneg m :
      (0:ℝ) ≤ m)]) (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)

/-- **The split bound.** For non-principal `χ`, `Re s = σ > 0` and `N ⩾ 1`,
`‖L(s, χ)‖ ⩽ Σ_{n ⩽ N} n^{−σ} + q (N + 1)^{−σ} + q ‖s‖ N^{−σ/2} (1 + 2/σ)`. -/
theorem Lps_norm_le_split {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖Lps χ s‖ ≤ (∑ m ∈ range N, ((m : ℝ) + 1) ^ (-s.re)) + q * ((N : ℝ) + 1) ^ (-s.re)
      + q * ‖s‖ * ((N : ℝ) ^ (-s.re / 2) * (1 + 2 / s.re)) := by
  rw [Lps_split hχ hs N]
  have hσ2 : 0 < s.re / 2 := by linarith
  have hsum := (lb_summable_rpow (s.re / 2) hσ2).mul_left
    ((q : ℝ) * ‖s‖ * (N : ℝ) ^ (-s.re / 2))
  have htail : ‖∑' m, LpsTerm χ (m + N) s‖ ≤ q * ‖s‖ * ((N : ℝ) ^ (-s.re / 2) * (1 + 2 / s.re)) := by
    refine (tsum_of_norm_bounded hsum.hasSum fun m => ?_).trans ?_
    · have := LpsTerm_tail_le hχ hs hN m; rw [← mul_assoc] at this; exact this
    · rw [tsum_mul_left, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      have := lb_tsum_rpow_le (s.re / 2) hσ2
      have e : 1 / (s.re / 2) = 2 / s.re := by field_simp
      linarith
  have hhead : ‖∑ m ∈ range N, χ ((m + 1 : ℕ) : ZMod q) * ((m : ℂ) + 1) ^ (-s)‖ ≤
      ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-s.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, sg_norm_natCpow]
    exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one χ _)
  have hbd : ‖charSum χ N * ((N : ℂ) + 1) ^ (-s)‖ ≤ q * ((N : ℝ) + 1) ^ (-s.re) := by
    rw [norm_mul, sg_norm_natCpow]
    exact mul_le_mul_of_nonneg_right (charSum_norm_le hχ N) (by positivity)
  calc _ ≤ ‖(∑ m ∈ range N, χ ((m + 1 : ℕ) : ZMod q) * ((m : ℂ) + 1) ^ (-s))
          - charSum χ N * ((N : ℂ) + 1) ^ (-s)‖ + ‖∑' m, LpsTerm χ (m + N) s‖ := norm_add_le _ _
    _ ≤ _ := by linarith [norm_sub_le (∑ m ∈ range N, χ ((m + 1 : ℕ) : ZMod q) *
          ((m : ℂ) + 1) ^ (-s)) (charSum χ N * ((N : ℂ) + 1) ^ (-s))]

/-- `log(q + 1) ⩾ 1` for `q ⩾ 2`. -/
theorem sg_log_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ Real.log ((q : ℝ) + 1) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith [Real.exp_one_lt_d9]

/-- `x^{−σ} = x⁻¹ e^{(1−σ) log x}`. -/
theorem sg_rpow_neg_eq {x σ : ℝ} (hx : 0 < x) :
    x ^ (-σ) = x⁻¹ * Real.exp ((1 - σ) * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, show x⁻¹ = Real.exp (-Real.log x) by
    rw [Real.exp_neg, Real.exp_log hx], ← Real.exp_add]
  ring_nf

/-- The head at `N = q²`: `Σ_{n ⩽ q²} n^{−σ} ⩽ e (1 + 2 log(q + 1))`. -/
theorem sg_head_le {q : ℕ} (hq2 : 2 ≤ q) {σ : ℝ}
    (hσ : 1 - 1 / (2 * Real.log ((q : ℝ) + 1)) ≤ σ) :
    ∑ m ∈ range (q ^ 2), ((m : ℝ) + 1) ^ (-σ) ≤
      Real.exp 1 * (1 + 2 * Real.log ((q : ℝ) + 1)) := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  set Lg := Real.log ((q : ℝ) + 1) with hLdef
  have hL1 : 1 ≤ Lg := sg_log_ge_one hq2
  have hlogq : Real.log q ≤ Lg := Real.log_le_log (by linarith) (by linarith)
  have hterm : ∀ m ∈ range (q ^ 2), ((m : ℝ) + 1) ^ (-σ) ≤ Real.exp 1 * ((m : ℝ) + 1)⁻¹ := by
    intro m hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmq : (m : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by
      have : m + 1 ≤ q ^ 2 := Finset.mem_range.mp hm
      exact_mod_cast this
    have hlogm : Real.log ((m : ℝ) + 1) ≤ 2 * Lg := by
      calc Real.log ((m : ℝ) + 1) ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log hm1 hmq
        _ = 2 * Real.log q := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Lg := by linarith
    have h2 : 1 - 1 / (2 * Lg) ≤ σ := hσ
    have hkey : (1 - σ) * Real.log ((m : ℝ) + 1) ≤ 1 := by
      have hlm0 : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
      rcases le_or_gt (1 - σ) 0 with h | h
      · nlinarith
      · have h1 : 1 - σ ≤ 1 / (2 * Lg) := by linarith
        calc (1 - σ) * Real.log ((m : ℝ) + 1) ≤ 1 / (2 * Lg) * (2 * Lg) :=
              mul_le_mul h1 hlogm hlm0 (by positivity)
          _ = 1 := by field_simp
    rw [sg_rpow_neg_eq hm1, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkey) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  have hh := harmonic_le_one_add_log (q ^ 2)
  have e : ((harmonic (q ^ 2) : ℚ) : ℝ) = ∑ m ∈ range (q ^ 2), ((m : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rfl
  rw [← e]
  have : Real.log ((q ^ 2 : ℕ) : ℝ) ≤ 2 * Lg := by
    push_cast; rw [Real.log_pow]; push_cast; linarith
  linarith

/-- The boundary term at `N = q²`: `q (q² + 1)^{−σ} ⩽ 1` for `σ ⩾ 1/2`. -/
theorem sg_boundary_le {q : ℕ} (hq2 : 2 ≤ q) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (q : ℝ) * (((q ^ 2 : ℕ) : ℝ) + 1) ^ (-σ) ≤ 1 := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  push_cast
  have h1 : ((q : ℝ) ^ 2 + 1) ^ (-σ) ≤ ((q : ℝ) ^ 2 + 1) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  have h2 : ((q : ℝ) ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ ((q : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h3 : ((q : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (q : ℝ)⁻¹ := by
    rw [show ((q : ℝ) ^ 2) = (q : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hq0.le]
    norm_num [Real.rpow_neg_one]
  calc (q : ℝ) * ((q : ℝ) ^ 2 + 1) ^ (-σ) ≤ q * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (h3 ▸ h1.trans h2) hq0.le
    _ = 1 := by field_simp

/-- The tail factor at `N = q²`: `q · (q²)^{−σ/2} ⩽ e^{1/2}`. -/
theorem sg_tail_le {q : ℕ} (hq2 : 2 ≤ q) {σ : ℝ}
    (hσ : 1 - 1 / (2 * Real.log ((q : ℝ) + 1)) ≤ σ) :
    (q : ℝ) * ((q ^ 2 : ℕ) : ℝ) ^ (-σ / 2) ≤ Real.exp (1 / 2) := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  set Lg := Real.log ((q : ℝ) + 1)
  have hL1 : 1 ≤ Lg := sg_log_ge_one hq2
  have hlogq : Real.log q ≤ Lg := Real.log_le_log (by linarith) (by linarith)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have e1 : ((q ^ 2 : ℕ) : ℝ) ^ (-σ / 2) = (q : ℝ) ^ (-σ) := by
    push_cast
    rw [show ((q : ℝ) ^ 2) = (q : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hq0.le]
    ring_nf
  rw [e1, sg_rpow_neg_eq hq0, ← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul]
  refine Real.exp_le_exp.mpr ?_
  rcases le_or_gt (1 - σ) 0 with h | h
  · nlinarith
  · have h1 : 1 - σ ≤ 1 / (2 * Lg) := by linarith
    calc (1 - σ) * Real.log q ≤ 1 / (2 * Lg) * Lg := mul_le_mul h1 hlogq hlogq0 (by positivity)
      _ = 1 / 2 := by field_simp

/-- **The log bound near `Re s = 1`.** For non-principal `χ` mod `q`, every `s` with
`1/2 ⩽ Re s`, `1 − 1/(2 log(q + 1)) ⩽ Re s` and `‖s‖ ⩽ 3` has
`‖L(s, χ)‖ ⩽ (3e + 1 + 15 e^{1/2}) log(q + 1)` (the split at `N = q²`). -/
theorem LFunction_norm_le_log {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hhalf : 1 / 2 ≤ s.re) (hσ : 1 - 1 / (2 * Real.log ((q : ℝ) + 1)) ≤ s.re)
    (hs3 : ‖s‖ ≤ 3) :
    ‖LFunction χ s‖ ≤ (3 * Real.exp 1 + 1 + 15 * Real.exp (1 / 2)) * Real.log ((q : ℝ) + 1) := by
  have hq2 : 2 ≤ q := zf_level_ge_two hχ
  have hL1 := sg_log_ge_one hq2
  have hσpos : 0 < s.re := by linarith
  rw [LFunction_eq_Lps hχ hσpos]
  have hN : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (Lps_norm_le_split hχ hσpos hN).trans ?_
  have hh := sg_head_le hq2 hσ
  have hb := sg_boundary_le hq2 hhalf
  have ht := sg_tail_le hq2 hσ
  have hfac : 1 + 2 / s.re ≤ 5 := by
    have : 2 / s.re ≤ 4 := by rw [div_le_iff₀ hσpos]; linarith
    linarith
  have htail : (q : ℝ) * ‖s‖ * (((q ^ 2 : ℕ) : ℝ) ^ (-s.re / 2) * (1 + 2 / s.re)) ≤
      15 * Real.exp (1 / 2) := by
    have e : (q : ℝ) * ‖s‖ * (((q ^ 2 : ℕ) : ℝ) ^ (-s.re / 2) * (1 + 2 / s.re)) =
        ((q : ℝ) * ((q ^ 2 : ℕ) : ℝ) ^ (-s.re / 2)) * (‖s‖ * (1 + 2 / s.re)) := by ring
    rw [e]
    have h0 : 0 ≤ (q : ℝ) * ((q ^ 2 : ℕ) : ℝ) ^ (-s.re / 2) := by positivity
    have h5 : ‖s‖ * (1 + 2 / s.re) ≤ 15 := by
      have : 0 ≤ 1 + 2 / s.re := by positivity
      nlinarith [norm_nonneg s]
    calc _ ≤ Real.exp (1 / 2) * 15 :=
          mul_le_mul ht h5 (by positivity) (Real.exp_pos _).le
      _ = 15 * Real.exp (1 / 2) := by ring
  have he := Real.exp_pos 1
  have he2 := Real.exp_pos (1 / 2)
  nlinarith

/-- The constant of the log bound, `3e + 1 + 15 e^{1/2}`. -/
noncomputable def sgK0 : ℝ := 3 * Real.exp 1 + 1 + 15 * Real.exp (1 / 2)

theorem sgK0_pos : 0 < sgK0 := by unfold sgK0; positivity

/-- **WS2 item 1.** `‖L(1, ψ)‖ ⩽ K log(q + 1)` for every non-principal `ψ` mod `q`, with
`K = sgK0 = 3e + 1 + 15 e^{1/2}`. Unconditional. -/
theorem LFunction_one_norm_le_log {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) :
    ‖LFunction ψ 1‖ ≤ sgK0 * Real.log ((q : ℝ) + 1) := by
  have hL1 := sg_log_ge_one (zf_level_ge_two hψ)
  refine LFunction_norm_le_log hψ (by simp; norm_num) ?_ (by simp)
  simp only [one_re]
  have : 0 < 1 / (2 * Real.log ((q : ℝ) + 1)) := by positivity
  linarith

/-- **WS2 item 2.** For non-principal `ψ` mod `q` and every `z` with
`1 − 1/(4 log(q + 1)) ⩽ Re z` and `‖z‖ ⩽ 2`, `‖L′(z, ψ)‖ ⩽ 4K log²(q + 1)` (`K = sgK0`), by
Cauchy's estimate on the circle of radius `1/(4 log(q + 1))`. In particular on the real segment
`[1 − 1/(4 log(q + 1)), 1]`. Unconditional. -/
theorem deriv_LFunction_norm_le_log {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1)
    {z : ℂ} (hz : 1 - 1 / (4 * Real.log ((q : ℝ) + 1)) ≤ z.re) (hz2 : ‖z‖ ≤ 2) :
    ‖deriv (LFunction ψ) z‖ ≤ 4 * sgK0 * Real.log ((q : ℝ) + 1) ^ 2 := by
  have hL1 := sg_log_ge_one (zf_level_ge_two hψ)
  set Lg := Real.log ((q : ℝ) + 1)
  have hLpos : 0 < Lg := by linarith
  set r := 1 / (4 * Lg) with hr
  have hr0 : 0 < r := by positivity
  have hr4 : r ≤ 1 / 4 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbound : ∀ w ∈ Metric.sphere z r, ‖LFunction ψ w‖ ≤ sgK0 * Lg := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hre : |w.re - z.re| ≤ r := by
      have := abs_re_le_norm (w - z); rw [sub_re] at this; linarith
    have hwre : z.re - r ≤ w.re := by linarith [(abs_le.mp hre).1]
    have h2r : 1 / (2 * Lg) = 2 * r := by rw [hr]; field_simp; ring
    refine LFunction_norm_le_log hψ ?_ ?_ ?_
    · have : 1 / (2 * Lg) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · linarith
    · have := norm_le_norm_add_norm_sub' w z
      linarith [norm_sub_rev w z]
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    ((differentiable_LFunction hψ).diffContOnCl) hbound
  calc ‖deriv (LFunction ψ) z‖ ≤ sgK0 * Lg / r := hc
    _ = 4 * sgK0 * Lg ^ 2 := by rw [hr]; field_simp

/-- **WS2 item 3 (the (12.11) conversion).** For a non-principal `ψ` mod `q` and a zero `β` of
`L(s, ψ)` with `1 − 1/(4 log(q + 1)) ⩽ β < 1`, `‖L(1, ψ)‖ ⩽ (1 − β) · 4K log²(q + 1)`.
The brief's range `1 − 1/log(q + 1)` is narrowed by the factor `4` (§46.0, change 4). -/
theorem LFunction_one_norm_le_of_zero {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ ≠ 1) {β : ℝ} (hβ : 1 - 1 / (4 * Real.log ((q : ℝ) + 1)) ≤ β) (hβ1 : β < 1)
    (hz : LFunction ψ β = 0) :
    ‖LFunction ψ 1‖ ≤ (1 - β) * (4 * sgK0 * Real.log ((q : ℝ) + 1) ^ 2) := by
  have hL1 := sg_log_ge_one (zf_level_ge_two hψ)
  have hβ0 : 0 ≤ β := by
    have : 1 / (4 * Real.log ((q : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set S : Set ℂ := {c : ℂ | β ≤ c.re} ∩ Metric.closedBall 0 1
  have hS : Convex ℝ S := (convex_halfSpace_re_ge (r := β)).inter (convex_closedBall 0 1)
  have hβS : (β : ℂ) ∈ S := ⟨by simp, by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hβ0]; linarith⟩
  have h1S : (1 : ℂ) ∈ S := ⟨by simp; linarith, by simp⟩
  have hmv := hS.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (differentiable_LFunction hψ) x)
    (fun x (hx : x ∈ S) => deriv_LFunction_norm_le_log hψ (le_trans hβ hx.1)
      (by have := hx.2; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith)) hβS h1S
  rw [hz, sub_zero] at hmv
  have e : ‖(1 : ℂ) - β‖ = 1 - β := by
    rw [show (1 : ℂ) - β = ((1 - β : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [e] at hmv
  linarith

/-- **WS2, the crude conversion for `χ₁`.** For non-principal `ψ` mod `q` and a zero `β` with
`3/4 ⩽ β < 1`, `‖L(1, ψ)‖ ⩽ 40 q (1 − β)` (Cauchy at radius `1/4` with Brief 85's bound at
`σ₀ = 1/2`). Used only for the exceptional character, whose modulus depends on `ε` alone. -/
theorem LFunction_one_norm_le_of_zero_crude {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ ≠ 1) {β : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hz : LFunction ψ β = 0) :
    ‖LFunction ψ 1‖ ≤ 40 * q * (1 - β) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hderiv : ∀ z : ℂ, 3 / 4 ≤ z.re → ‖z‖ ≤ 1 → ‖deriv (LFunction ψ) z‖ ≤ 40 * q := by
    intro z hz hz1
    have hbound : ∀ w ∈ Metric.sphere z (1 / 4), ‖LFunction ψ w‖ ≤ 10 * q := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hre : |w.re - z.re| ≤ 1 / 4 := by
        have := abs_re_le_norm (w - z); rw [sub_re] at this; linarith
      have hwre : 1 / 2 ≤ w.re := by linarith [(abs_le.mp hre).1]
      have hw2 : ‖w‖ ≤ 5 / 4 := by
        have := norm_le_norm_add_norm_sub' w z
        linarith [norm_sub_rev w z]
      rw [LFunction_eq_Lps hψ (by linarith)]
      refine (Lps_norm_le hψ (by norm_num : (0 : ℝ) < 1 / 2) hwre).trans ?_
      have : (q : ℝ) * ‖w‖ ≤ q * (5 / 4) := mul_le_mul_of_nonneg_left hw2 hq0
      nlinarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      ((differentiable_LFunction hψ).diffContOnCl) hbound
    linarith
  set S : Set ℂ := {c : ℂ | β ≤ c.re} ∩ Metric.closedBall 0 1
  have hS : Convex ℝ S := (convex_halfSpace_re_ge (r := β)).inter (convex_closedBall 0 1)
  have hβS : (β : ℂ) ∈ S := ⟨by simp, by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]; linarith⟩
  have h1S : (1 : ℂ) ∈ S := ⟨by simp; linarith, by simp⟩
  have hmv := hS.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (differentiable_LFunction hψ) x)
    (fun x (hx : x ∈ S) => hderiv x (le_trans hβ hx.1)
      (by have := hx.2; rwa [Metric.mem_closedBall, dist_zero_right] at this)) hβS h1S
  rw [hz, sub_zero] at hmv
  have e : ‖(1 : ℂ) - β‖ = 1 - β := by
    rw [show (1 : ℂ) - β = ((1 - β : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [e] at hmv
  linarith

/-- **WS2 item 5 (realness).** For a real non-principal `ψ` and real `σ`, `L(σ, ψ)` is real. -/
theorem LFunction_real_im_eq_zero {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ2 : ψ ^ 2 = 1) (hψ : ψ ≠ 1) (σ : ℝ) : (LFunction ψ σ).im = 0 := by
  have h := zf_LFunction_conj hψ2 hψ σ
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Goldfeld's `F(w) = ζ(w) L(w, χ) L(w, χ₁) L(w, χχ₁)`. -/
noncomputable def goldFL {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    (w : ℂ) : ℂ :=
  riemannZeta w * LFunction χ w * LFunction χ₁ w * LFunction (liftMul χ χ₁) w

/-- **WS2 item 4 (the growth of `F`).** There is an absolute `K` with
`‖F(w)‖ ‖w − 1‖ ⩽ K q² q₁² (‖w‖ + 2)⁵` for `Re w ⩾ 1/4`, `w ≠ 1`, whenever `χ`, `χ₁` and
`χχ₁` are non-principal. Exponents: `2` in `q` and in `q₁` (the moduli `q`, `q₁`, `q q₁`), `5`
in `‖w‖` (`2` from `(w − 1)ζ(w)`, `1` from each `L`). On the line `Re w = β₁ − 1/2`,
`‖w − 1‖ ⩾ (|t| + 3)/7`, so `‖F‖ ≪ q² q₁² (|t| + 3)⁴`. Unconditional (Brief 85 at `σ₀ = 1/4`). -/
theorem goldFL_norm_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁), χ ≠ 1 → χ₁ ≠ 1 →
    liftMul χ χ₁ ≠ 1 → ∀ w : ℂ, w ≠ 1 → 1 / 4 ≤ w.re →
      ‖goldFL χ χ₁ w‖ * ‖w - 1‖ ≤ K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * (‖w‖ + 2) ^ 5 := by
  obtain ⟨Kz, hKz, hz⟩ := sub_one_mul_riemannZeta_norm_le (1 / 4) (by norm_num)
  obtain ⟨KL, hKL, hL⟩ := LFunction_norm_le_nonprincipal (1 / 4) (by norm_num)
  refine ⟨Kz * KL ^ 3, by positivity, fun q q₁ _ _ χ χ₁ hχ hχ₁ hψ w hw1 hre => ?_⟩
  have h0 := hz w hw1 hre
  have h1 := hL q χ hχ w hre
  have h2 := hL q₁ χ₁ hχ₁ w hre
  have h3 := hL (q * q₁) (liftMul χ χ₁) hψ w hre
  push_cast at h3
  have e : ‖goldFL χ χ₁ w‖ * ‖w - 1‖ = ‖(w - 1) * riemannZeta w‖ * ‖LFunction χ w‖ *
      ‖LFunction χ₁ w‖ * ‖LFunction (liftMul χ χ₁) w‖ := by
    rw [goldFL]; simp only [norm_mul]; ring
  rw [e]
  have hw : 0 ≤ ‖w‖ + 2 := by positivity
  calc _ ≤ (Kz * (‖w‖ + 2) ^ 2) * (KL * q * (‖w‖ + 2)) * (KL * q₁ * (‖w‖ + 2)) *
        (KL * (q * q₁) * (‖w‖ + 2)) := by gcongr
    _ = Kz * KL ^ 3 * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * (‖w‖ + 2) ^ 5 := by ring

/-! ### WS3 item 1: the Riesz–Mellin identity for the weight `(1 − u)₊⁵` -/

/-- The weight `(1 − u)₊⁵`, as a complex-valued function of a real variable. -/
noncomputable def rieszW (u : ℝ) : ℂ := if u ≤ 1 then (((1 - u : ℝ) : ℂ)) ^ 5 else 0

/-- Its Mellin transform `Φ₅(s) = 120/(s(s + 1)(s + 2)(s + 3)(s + 4)(s + 5))`. -/
noncomputable def phi5 (s : ℂ) : ℂ := 120 / (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5))

theorem rieszW_continuous : Continuous rieszW := by
  unfold rieszW
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro x hx; rw [hx]; simp

theorem rieszW_of_le {u : ℝ} (hu : u ≤ 1) : rieszW u = (((1 - u : ℝ) : ℂ)) ^ 5 := by
  simp [rieszW, hu]

theorem rieszW_of_gt {u : ℝ} (hu : 1 < u) : rieszW u = 0 := by
  simp [rieszW, not_le.mpr hu]

theorem sg_add_nat_ne_zero {s : ℂ} (hs : 0 < s.re) (k : ℕ) : s + k ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- `Γ(s + 6) = s(s + 1)⋯(s + 5) Γ(s)`. -/
theorem sg_Gamma_add_six {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma (s + 6) =
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * Complex.Gamma s := by
  have h : ∀ k : ℕ, Complex.Gamma (s + k + 1) = (s + k) * Complex.Gamma (s + k) :=
    fun k => Complex.Gamma_add_one _ (sg_add_nat_ne_zero hs k)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  push_cast at h0 h1 h2 h3 h4 h5
  simp only [add_zero] at h0
  rw [show s + 6 = s + 5 + 1 by ring, h5, show s + 5 = s + 4 + 1 by ring, h4,
    show s + 4 = s + 3 + 1 by ring, h3, show s + 3 = s + 2 + 1 by ring, h2,
    show s + 2 = s + 1 + 1 by ring, h1, h0]
  ring

/-- `B(s, 6) = Φ₅(s)` for `Re s > 0`. -/
theorem betaIntegral_six {s : ℂ} (hs : 0 < s.re) : Complex.betaIntegral s 6 = phi5 s := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs (by norm_num : (0 : ℝ) < (6 : ℂ).re)
  have h6 : Complex.Gamma 6 = 120 := by
    have := Complex.Gamma_nat_eq_factorial 5
    rw [show ((5 : ℕ) : ℂ) + 1 = 6 by norm_num] at this
    rw [this]; norm_num [Nat.factorial]
  rw [h6, sg_Gamma_add_six hs] at h
  have hG := Complex.Gamma_ne_zero_of_re_pos hs
  have hp : s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) ≠ 0 := by
    have := sg_add_nat_ne_zero hs
    have h0 : s ≠ 0 := by simpa using this 0
    have h1 := this 1; have h2 := this 2; have h3 := this 3; have h4 := this 4; have h5 := this 5
    push_cast at h1 h2 h3 h4 h5
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4) h5
  rw [phi5, eq_div_iff hp]
  have : Complex.Gamma s * (Complex.betaIntegral s 6 *
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5))) = Complex.Gamma s * 120 := by
    rw [h]; ring
  exact mul_left_cancel₀ hG this

/-- **The Mellin transform of the weight.** `∫₀^∞ u^{s−1} (1 − u)₊⁵ du = Φ₅(s)` for `Re s > 0`. -/
theorem mellin_rieszW {s : ℂ} (hs : 0 < s.re) : mellin rieszW s = phi5 s := by
  rw [← betaIntegral_six hs, mellin, Complex.betaIntegral]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self (fun t ht => by
      rw [rieszW_of_gt (by
        have := ht.2; simp only [Set.mem_Ioc, not_and, not_le] at this; exact this ht.1), smul_zero])]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [rieszW_of_le ht.2, smul_eq_mul, show (6 : ℂ) - 1 = ((5 : ℕ) : ℂ) by norm_num,
    Complex.cpow_natCast]
  push_cast; ring

/-- `‖Φ₅(c + iy)‖ ⩽ 3840/(c (1 + |y|)⁵)` for `c > 0`. -/
theorem phi5_norm_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖phi5 (c + y * I)‖ ≤ 3840 / c * (1 + ‖y‖) ^ (-(5 : ℝ)) := by
  set s : ℂ := c + y * I
  have hre : s.re = c := by simp [s]
  have him : s.im = y := by simp [s]
  have hj : ∀ j : ℕ, 1 ≤ j → (1 + ‖y‖) / 2 ≤ ‖s + j‖ := by
    intro j hj
    have h1 : |y| ≤ ‖s + j‖ := by
      have := abs_im_le_norm (s + j); simp [him] at this; exact this
    have h2 : 1 ≤ ‖s + j‖ := by
      have := abs_re_le_norm (s + j)
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      simp [hre] at this
      rw [abs_of_pos (by linarith)] at this; linarith
    rw [Real.norm_eq_abs]; linarith
  have h0 : c ≤ ‖s‖ := by
    have := abs_re_le_norm s; rw [hre, abs_of_pos hc] at this; exact this
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hprod : c * ((1 + ‖y‖) / 2) ^ 5 ≤ ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)‖ := by
    have e : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)‖ =
        ‖s‖ * ‖s + (1 : ℕ)‖ * ‖s + (2 : ℕ)‖ * ‖s + (3 : ℕ)‖ * ‖s + (4 : ℕ)‖ * ‖s + (5 : ℕ)‖ := by
      simp only [norm_mul]; push_cast; ring
    rw [e]
    have a1 := hj 1 le_rfl; have a2 := hj 2 (by norm_num); have a3 := hj 3 (by norm_num)
    have a4 := hj 4 (by norm_num); have a5 := hj 5 (by norm_num)
    have hb : 0 ≤ (1 + ‖y‖) / 2 := by positivity
    calc c * ((1 + ‖y‖) / 2) ^ 5 = c * ((1 + ‖y‖) / 2) * ((1 + ‖y‖) / 2) * ((1 + ‖y‖) / 2) *
          ((1 + ‖y‖) / 2) * ((1 + ‖y‖) / 2) := by ring
      _ ≤ _ := by gcongr
  have hpos : 0 < c * ((1 + ‖y‖) / 2) ^ 5 := by positivity
  rw [phi5, norm_div, show ‖(120 : ℂ)‖ = 120 by norm_num, div_le_iff₀ (lt_of_lt_of_le hpos hprod)]
  have e2 : (1 + ‖y‖) ^ (-(5 : ℝ)) = ((1 + ‖y‖) ^ 5)⁻¹ := by
    rw [Real.rpow_neg hy.le]; norm_cast
  rw [e2]
  have : 3840 / c * ((1 + ‖y‖) ^ 5)⁻¹ * (c * ((1 + ‖y‖) / 2) ^ 5) = 120 := by
    field_simp; ring
  calc (120 : ℝ) = 3840 / c * ((1 + ‖y‖) ^ 5)⁻¹ * (c * ((1 + ‖y‖) / 2) ^ 5) := this.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The denominator of `Φ₅` does not vanish when `s + k ≠ 0` for `k = 0, …, 5`. -/
theorem phi5_denom_ne_zero {s : ℂ} (h : ∀ k : ℕ, k ≤ 5 → s + k ≠ 0) :
    s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) ≠ 0 := by
  have h0 : s ≠ 0 := by simpa using h 0 (by norm_num)
  have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  push_cast at h1 h2 h3 h4 h5
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4) h5

theorem phi5_differentiableAt {s : ℂ} (h : ∀ k : ℕ, k ≤ 5 → s + k ≠ 0) :
    DifferentiableAt ℂ phi5 s := by
  have hp : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)) s :=
    by fun_prop
  exact (differentiableAt_const (120 : ℂ)).div hp (phi5_denom_ne_zero h)

theorem phi5_continuousOn_line {c : ℝ} (hc : 0 < c) :
    Continuous fun y : ℝ => phi5 (c + y * I) := by
  have hl : Continuous fun y : ℝ => (c : ℂ) + y * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hd := phi5_differentiableAt (s := c + y * I) fun k _ =>
    sg_add_nat_ne_zero (by simpa using hc) k
  exact ContinuousAt.comp (g := phi5) (f := fun y : ℝ => (c : ℂ) + y * I) hd.continuousAt
    hl.continuousAt

/-- `Φ₅` is integrable on every vertical line `Re s = c > 0`. -/
theorem phi5_integrable {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable fun y : ℝ => phi5 (c + y * I) := by
  have hint : MeasureTheory.Integrable fun y : ℝ => 3840 / c * (1 + ‖y‖) ^ (-(5 : ℝ)) :=
    (integrable_one_add_norm (by norm_num)).const_mul _
  refine hint.mono' (phi5_continuousOn_line hc).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y => phi5_norm_le hc y

theorem rieszW_mellinConvergent {c : ℝ} (hc : 0 < c) : MellinConvergent rieszW c := by
  refine mellinConvergent_of_isBigO_rpow (a := c + 1) (b := 0)
    (rieszW_continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) ?_ (by simp) ?_
    (by simpa using hc)
  · refine Asymptotics.IsBigO.congr' (Asymptotics.isBigO_zero _ _) ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_gt_atTop 1] with u hu
    rw [rieszW_of_gt hu]
  · have : (fun x : ℝ => x ^ (-(0 : ℝ))) = fun _ => (1 : ℝ) := by
      funext x; simp
    rw [this]
    exact (rieszW_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

/-- **WS3 item 1: the Riesz–Mellin identity.** For `c > 0` and `y > 0`,
`(2π)⁻¹ ∫ y^{c + it} Φ₅(c + it) dt = (1 − 1/y)⁵` if `y ⩾ 1`, and `0` otherwise. Route: mathlib's
Mellin inversion theorem (`mellinInv_mellin_eq`) for the continuous function `(1 − u)₊⁵`, whose
Mellin transform is the Beta integral `B(s, 6) = Γ(s)Γ(6)/Γ(s + 6) = Φ₅(s)`. Unconditional. -/
theorem rieszMellin {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * phi5 (c + t * I) =
      rieszW (1 / y) := by
  have hx : 0 < 1 / y := by positivity
  have hc' : 0 < ((c : ℂ) + 0 * I).re := by simpa using hc
  have hline : ∀ t : ℝ, mellin rieszW ((c : ℂ) + t * I) = phi5 ((c : ℂ) + t * I) :=
    fun t => mellin_rieszW (by simpa using hc)
  have hV : Complex.VerticalIntegrable (mellin rieszW) c := by
    unfold Complex.VerticalIntegrable
    simp only [hline]
    exact phi5_integrable hc
  have hinv := mellinInv_mellin_eq c rieszW hx (rieszW_mellinConvergent hc) hV
    rieszW_continuous.continuousAt
  have harg : ((y : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm
  have hpt : ∀ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * phi5 (c + t * I) =
      (((1 / y : ℝ) : ℂ)) ^ (-((c : ℂ) + t * I)) • mellin rieszW ((c : ℂ) + t * I) := by
    intro t
    rw [hline, smul_eq_mul, one_div, Complex.ofReal_inv, Complex.inv_cpow _ _ harg,
      Complex.cpow_neg, inv_inv]
  have key : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * phi5 (c + t * I)) =
      ∫ t : ℝ, (((1 / y : ℝ) : ℂ)) ^ (-((c : ℂ) + t * I)) • mellin rieszW ((c : ℂ) + t * I) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [key]
  exact hinv

/-! ### WS3 item 2: the smoothed sum as a contour integral on `Re s = c` -/

/-- The integrand `F(β + s) X^s Φ₅(s)`. -/
noncomputable def goldIntegrand {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) (β X : ℝ) (s : ℂ) : ℂ :=
  goldFL χ χ₁ ((β : ℂ) + s) * (X : ℂ) ^ s * phi5 s

/-- The smoothed sum `S = Σ f(n) n^{−β} (1 − n/X)₊⁵`. -/
noncomputable def goldSum {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    (β X : ℝ) : ℂ :=
  ∑' n : ℕ, goldF χ χ₁ n * (n : ℂ) ^ (-(β : ℂ)) * rieszW (n / X)

theorem sg_natCpow_ne_zero {n : ℕ} (hn : n ≠ 0) (w : ℂ) : (n : ℂ) ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact Complex.exp_ne_zero _

/-- `f(n) n^{−β−s} X^s = f(n) n^{−β} (X/n)^s` for `n ⩾ 1`, `X > 0`. -/
theorem goldF_term_cpow {q q₁ : ℕ} (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁)
    {β X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    LSeries.term (fun n => goldF χ χ₁ n) ((β : ℂ) + s) n * (X : ℂ) ^ s =
      goldF χ χ₁ n * (n : ℂ) ^ (-(β : ℂ)) * (((X / n : ℝ) : ℂ)) ^ s := by
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have harg : ((n : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hnr.le]; exact Real.pi_ne_zero.symm
  have e1 : (n : ℂ) ^ ((β : ℂ) + s) = (n : ℂ) ^ (β : ℂ) * (n : ℂ) ^ s := Complex.cpow_add _ _ hn0
  have e2 : (((X / n : ℝ) : ℂ)) ^ s = (X : ℂ) ^ s * ((n : ℂ) ^ s)⁻¹ := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hX.le
      (inv_nonneg.mpr hnr.le), Complex.ofReal_inv, Complex.inv_cpow _ _ harg,
      Complex.ofReal_natCast]
  rw [e1, e2, Complex.cpow_neg]
  have h1 := sg_natCpow_ne_zero hn (β : ℂ)
  have h2 := sg_natCpow_ne_zero hn s
  field_simp

/-- `t ↦ y^{c + it} Φ₅(c + it)` is integrable for `y, c > 0`. -/
theorem cpow_phi5_integrable {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    MeasureTheory.Integrable fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I) * phi5 (c + t * I) := by
  have hl : Continuous fun t : ℝ => (c : ℂ) + t * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm : Continuous fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I) :=
    hl.const_cpow (Or.inl (by exact_mod_cast hy.ne'))
  refine ((phi5_integrable hc).norm.const_mul (y ^ c)).mono'
    (hm.mul (phi5_continuousOn_line hc)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp

open Classical in
/-- **WS3 item 2: the sum as an integral.** For `c > 0` with `β + c > 1` and `X > 0`,
`(2π)⁻¹ ∫ F(β + c + it) X^{c + it} Φ₅(c + it) dt = Σ f(n) n^{−β} (1 − n/X)₊⁵`. The interchange of
sum and integral is proved (`integral_tsum_of_summable_integral_norm`), from the absolute
convergence of `Σ f(n) n^{−β−c}`. Unconditional. -/
theorem goldSum_eq_integral {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) {β c X : ℝ} (hc : 0 < c) (hβc : 1 < β + c) (hX : 0 < X) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, goldIntegrand χ χ₁ β X (c + t * I) = goldSum χ χ₁ β X := by
  set Fn : ℕ → ℝ → ℂ := fun n t => LSeries.term (fun n => goldF χ χ₁ n) ((β : ℂ) + (c + t * I)) n *
    ((X : ℂ) ^ ((c : ℂ) + t * I) * phi5 (c + t * I)) with hFn
  have hre : ∀ t : ℝ, 1 < ((β : ℂ) + (c + t * I)).re := fun t => by simpa using hβc
  have hpt : ∀ t : ℝ, goldIntegrand χ χ₁ β X (c + t * I) = ∑' n, Fn n t := by
    intro t
    rw [hFn, tsum_mul_right, goldIntegrand, goldFL, ← LSeries_goldF χ χ₁ (hre t), LSeries]
    ring
  -- each term, explicitly
  have hval : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ, Fn n t = goldF χ χ₁ n * (n : ℂ) ^ (-(β : ℂ)) *
      ((((X / n : ℝ) : ℂ)) ^ ((c : ℂ) + t * I) * phi5 (c + t * I)) := by
    intro n hn t
    rw [hFn]; simp only
    rw [← mul_assoc, goldF_term_cpow χ χ₁ hX hn, mul_assoc]
  have hXn : ∀ n : ℕ, n ≠ 0 → 0 < X / n := fun n hn =>
    div_pos hX (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hzero : ∀ t : ℝ, Fn 0 t = 0 := fun t => by rw [hFn]; simp
  have hint : ∀ n, MeasureTheory.Integrable (Fn n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : Fn 0 = fun _ => 0 := funext hzero
      rw [this]; exact MeasureTheory.integrable_zero _ _ _
    · have : Fn n = fun t : ℝ => goldF χ χ₁ n * (n : ℂ) ^ (-(β : ℂ)) *
          ((((X / n : ℝ) : ℂ)) ^ ((c : ℂ) + t * I) * phi5 (c + t * I)) := funext (hval n hn)
      rw [this]
      exact (cpow_phi5_integrable (hXn n hn) hc).const_mul _
  have hnorm : ∀ n t, ‖Fn n t‖ = ‖LSeries.term (fun n => goldF χ χ₁ n) ((β + c : ℝ) : ℂ) n‖ *
      (X ^ c * ‖phi5 (c + t * I)‖) := by
    intro n t
    rw [hFn]; simp only
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX, LSeries.norm_term_eq,
      LSeries.norm_term_eq]
    simp
  have hsum : Summable fun n => ∫ t, ‖Fn n t‖ := by
    simp_rw [hnorm, MeasureTheory.integral_const_mul]
    have hs : 1 < (((β + c : ℝ) : ℂ)).re := by simpa using hβc
    exact (summable_norm_iff.mpr (LSeriesSummable_goldF χ χ₁ hs)).mul_right _
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hint hsum
  have hI : ∀ n : ℕ, (1 / (2 * Real.pi)) • ∫ t, Fn n t =
      goldF χ χ₁ n * (n : ℂ) ^ (-(β : ℂ)) * rieszW (n / X) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hzero]
    · rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (hval n hn)),
        MeasureTheory.integral_const_mul, ← mul_smul_comm, rieszMellin hc (hXn n hn), one_div_div]
  have hfin := (hhas.const_smul (1 / (2 * Real.pi))).tsum_eq
  rw [goldSum, ← tsum_congr hI, hfin]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)

/-! ### WS3 item 3: the shift to `Re s = −1/2` -/

/-- `(w − 1)ζ(w)`, continued to `w = 1` with value `1` (mathlib's `LFunctionTrivChar₁ 1`). -/
theorem zeta1_eq {w : ℂ} (hw : w ≠ 1) :
    LFunctionTrivChar₁ 1 w = (w - 1) * riemannZeta w := by
  rw [LFunctionTrivChar₁, Function.update_of_ne hw, LFunctionTrivChar, LFunction_modOne_eq]

theorem zeta1_one : LFunctionTrivChar₁ 1 1 = 1 := by
  rw [LFunctionTrivChar₁, Function.update_self]; simp

/-- The entire function `P(s) = (s + β − 1)ζ(s + β) L(s + β, χ) L(s + β, χ₁) L(s + β, χχ₁)`. -/
noncomputable def goldP {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ) (s : ℂ) : ℂ :=
  LFunctionTrivChar₁ 1 ((β : ℂ) + s) * LFunction χ ((β : ℂ) + s) * LFunction χ₁ ((β : ℂ) + s) *
    LFunction (liftMul χ χ₁) ((β : ℂ) + s)

theorem goldP_differentiable {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1) (hψ : liftMul χ χ₁ ≠ 1) (β : ℝ) :
    Differentiable ℂ (goldP χ χ₁ β) := by
  have hs : Differentiable ℂ fun s : ℂ => (β : ℂ) + s := (differentiable_const _).add differentiable_id
  unfold goldP
  exact (((differentiable_LFunctionTrivChar₁ 1).comp hs).mul
    ((differentiable_LFunction hχ).comp hs)).mul ((differentiable_LFunction hχ₁).comp hs) |>.mul
    ((differentiable_LFunction hψ).comp hs)

theorem goldP_zero {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} {β : ℝ} (hz : LFunction χ₁ β = 0) : goldP χ χ₁ β 0 = 0 := by
  simp [goldP, hz]

/-- `F(β + s)(s − (1 − β)) = P(s)` when `β + s ≠ 1`. -/
theorem goldFL_mul_eq {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ) {s : ℂ} (hs : (β : ℂ) + s ≠ 1) :
    goldFL χ χ₁ ((β : ℂ) + s) * (s - (1 - β)) = goldP χ χ₁ β s := by
  rw [goldP, zeta1_eq hs, goldFL]; ring

/-- `Q = dslope P 0`, entire, with `s Q(s) = P(s)` when `P(0) = 0`. -/
noncomputable def goldQ {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ) : ℂ → ℂ :=
  dslope (goldP χ χ₁ β) 0

theorem goldQ_mul {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} {β : ℝ} (hz : LFunction χ₁ β = 0) (s : ℂ) :
    s * goldQ χ χ₁ β s = goldP χ χ₁ β s := by
  have := sub_smul_dslope (goldP χ χ₁ β) 0 s
  rw [goldP_zero hz, sub_zero, sub_zero, smul_eq_mul] at this
  exact this

theorem goldQ_differentiable {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1) (hψ : liftMul χ χ₁ ≠ 1) (β : ℝ) :
    Differentiable ℂ (goldQ χ χ₁ β) := by
  rw [← differentiableOn_univ]
  exact (differentiableOn_dslope Filter.univ_mem).mpr
    (goldP_differentiable hχ hχ₁ hψ β).differentiableOn

/-- `R(s) = (s + 1)(s + 2)(s + 3)(s + 4)(s + 5)`, so that `Φ₅(s) = 120/(s R(s))`. -/
noncomputable def phiR (s : ℂ) : ℂ := (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)

theorem phiR_ne_zero {s : ℂ} (hs : -1 < s.re) : phiR s ≠ 0 := by
  have h : ∀ k : ℕ, 1 ≤ k → s + k ≠ 0 := by
    intro k hk h; have := congrArg Complex.re h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp at this; linarith
  have h1 := h 1 le_rfl; have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  push_cast at h1 h2 h3 h4 h5
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5

theorem phi5_eq_phiR (s : ℂ) : phi5 s = 120 / (s * phiR s) := by
  rw [phi5, phiR]; ring_nf

/-- The holomorphic part `H(s) = Q(s) X^s · 120/R(s)` (holomorphic on `Re s > −1`). -/
noncomputable def goldH {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) (β X : ℝ) (s : ℂ) : ℂ :=
  goldQ χ χ₁ β s * (X : ℂ) ^ s * (120 / phiR s)

theorem goldH_differentiableAt {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1) (hψ : liftMul χ χ₁ ≠ 1)
    (β : ℝ) {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (goldH χ χ₁ β X) s := by
  have hl : ∀ k : ℂ, DifferentiableAt ℂ (fun s : ℂ => s + k) s :=
    fun k => differentiableAt_id.add (differentiableAt_const k)
  have hR : DifferentiableAt ℂ phiR s :=
    ((((hl 1).mul (hl 2)).mul (hl 3)).mul (hl 4)).mul (hl 5)
  have hXs : DifferentiableAt ℂ (fun s : ℂ => (X : ℂ) ^ s) s :=
    (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast hX.ne'))
  have hQ : DifferentiableAt ℂ (goldQ χ χ₁ β) s := (goldQ_differentiable hχ hχ₁ hψ β) s
  have h120 : DifferentiableAt ℂ (fun s : ℂ => 120 / phiR s) s :=
    (differentiableAt_const (c := (120 : ℂ))).div hR (phiR_ne_zero hs)
  have e : goldH χ χ₁ β X = fun s => goldQ χ χ₁ β s * (X : ℂ) ^ s * (120 / phiR s) := rfl
  rw [e]
  exact (hQ.mul hXs).mul h120

/-- **The integrand off its two singular points.** `G(s) = H(s)/(s − (1 − β))` for
`s ∉ {0, 1 − β}` with `Re s > −1`. -/
theorem goldIntegrand_eq_H {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} {β : ℝ} (hz : LFunction χ₁ β = 0) (X : ℝ) {s : ℂ}
    (hs : -1 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1 - β) :
    goldIntegrand χ χ₁ β X s = goldH χ χ₁ β X s / (s - (1 - β)) := by
  have hb : (β : ℂ) + s ≠ 1 := fun h => hs1 (by rw [← h]; ring)
  have hd : s - (1 - β) ≠ 0 := sub_ne_zero.mpr hs1
  have hR := phiR_ne_zero hs
  have h1 := goldFL_mul_eq χ χ₁ β hb
  have h2 := goldQ_mul (χ := χ) hz s
  have hF : goldFL χ χ₁ ((β : ℂ) + s) = s * goldQ χ χ₁ β s / (s - (1 - β)) := by
    rw [h2, ← h1]; field_simp
  rw [goldIntegrand, hF, goldH, phi5_eq_phiR]
  field_simp

/-- **The residue.** `H(1 − β) = L(1, χ) L(1, χ₁) L(1, χχ₁) X^{1−β} Φ₅(1 − β)` for `β < 1`. -/
theorem goldH_residue {q q₁ : ℕ} [NeZero q] [NeZero q₁] {χ : DirichletCharacter ℂ q}
    {χ₁ : DirichletCharacter ℂ q₁} {β : ℝ} (hz : LFunction χ₁ β = 0) (hβ1 : β < 1) (X : ℝ) :
    goldH χ χ₁ β X (1 - β) = LFunction χ 1 * LFunction χ₁ 1 * LFunction (liftMul χ χ₁) 1 *
      (X : ℂ) ^ ((1 : ℂ) - β) * phi5 (1 - β) := by
  have hs0 : (1 : ℂ) - β ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : -1 < ((1 : ℂ) - β).re := by simp; linarith
  have hR := phiR_ne_zero hre
  have h2 := goldQ_mul (χ := χ) hz (1 - β)
  have hP : goldP χ χ₁ β (1 - β) = LFunction χ 1 * LFunction χ₁ 1 * LFunction (liftMul χ χ₁) 1 := by
    rw [goldP, show (β : ℂ) + (1 - β) = 1 by ring, zeta1_one]; ring
  have hQ : goldQ χ χ₁ β (1 - β) = goldP χ χ₁ β (1 - β) / (1 - β) := by
    rw [← h2]; field_simp
  rw [goldH, hQ, hP, phi5_eq_phiR]
  field_simp

theorem sg_isOpen_re_gt : IsOpen {s : ℂ | -1 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The filled function `dslope H (1 − β)` is holomorphic on `Re s > −1`. -/
theorem goldH_dslope_differentiableOn {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1)
    (hψ : liftMul χ χ₁ ≠ 1) {β X : ℝ} (hβ1 : β < 1) (hX : 0 < X) :
    DifferentiableOn ℂ (dslope (goldH χ χ₁ β X) (1 - β)) {s : ℂ | -1 < s.re} := by
  have hmem : {s : ℂ | -1 < s.re} ∈ nhds ((1 : ℂ) - β) :=
    sg_isOpen_re_gt.mem_nhds (by simp; linarith)
  exact (differentiableOn_dslope hmem).mpr fun s hs =>
    (goldH_differentiableAt hχ hχ₁ hψ β hX hs).differentiableWithinAt

/-- **The rectangle.** For `T ⩾ 1` the boundary integral of `G` over `[−1/2, 2] × [−T, T]` is
`2πi H(1 − β)`: `rectBoundary_residue` is applied to the principal part at `1 − β` plus the filled
function `dslope H (1 − β)`, holomorphic on the closed rectangle; the removable point `s = 0` is
absorbed into `H` (through `Q = dslope P 0`), never passed to the residue lemma unfilled. -/
theorem goldIntegrand_rectBoundary {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1)
    (hψ : liftMul χ χ₁ ≠ 1) {β X : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hz : LFunction χ₁ β = 0)
    (hX : 0 < X) {T : ℝ} (hT : 1 ≤ T) :
    rectBoundary (goldIntegrand χ χ₁ β X) (((-1 / 2 : ℝ) : ℂ) - T * I) (((2 : ℝ) : ℂ) + T * I) =
      2 * Real.pi * I * goldH χ χ₁ β X (1 - β) := by
  set s₀ : ℂ := 1 - β with hs₀
  set H := goldH χ χ₁ β X
  have hT0 : 0 ≤ T := by linarith
  have ez1 : (((-1 / 2 : ℝ) : ℂ) - T * I).re = -1 / 2 := by simp
  have ez2 : (((-1 / 2 : ℝ) : ℂ) - T * I).im = -T := by simp
  have ew1 : (((2 : ℝ) : ℂ) + T * I).re = 2 := by simp
  have ew2 : (((2 : ℝ) : ℂ) + T * I).im = T := by simp
  have hs₀re : s₀.re = 1 - β := by simp [hs₀]
  have hs₀im : s₀.im = 0 := by simp [hs₀]
  have hpp : ∀ s : ℂ, principalPart {s₀} 1 (fun _ _ => H s₀) s = H s₀ / (s - s₀) := by
    intro s; simp [principalPart, div_eq_mul_inv]
  have hpt : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      (s.re = -1 / 2 ∨ s.re = 2 ∨ |s.im| = T) →
      goldIntegrand χ χ₁ β X s = principalPart {s₀} 1 (fun _ _ => H s₀) s + dslope H s₀ s := by
    intro s h1 _ _ he
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at he; rcases he with h | h | h <;> linarith
    have hs1 : s ≠ s₀ := by
      rintro rfl; rw [hs₀re, hs₀im, abs_zero] at he
      rcases he with h | h | h <;> linarith
    rw [hpp, goldIntegrand_eq_H hz X (by linarith) hs0 hs1, ps_dslope_expand H hs1]
  have hU : ([[(-1 / 2 : ℝ), 2]] ×ℂ [[-T, T]]) ⊆ {s : ℂ | -1 < s.re} := by
    intro s hs
    rw [mem_reProdIm, Set.uIcc_of_le (by norm_num)] at hs
    show -1 < s.re; linarith [hs.1.1]
  have hD := goldH_dslope_differentiableOn hχ hχ₁ hψ hβ1 hX
  have hP : ∀ p ∈ ({s₀} : Finset ℂ),
      InOpenRect (((-1 / 2 : ℝ) : ℂ) - T * I) (((2 : ℝ) : ℂ) + T * I) p := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ez1, hs₀re]; linarith
    · rw [ew1, hs₀re]; linarith
    · rw [ez2, hs₀im]; linarith
    · rw [ew2, hs₀im]; linarith
  have hc : ContinuousOn (dslope H s₀)
      ([[(((-1 / 2 : ℝ) : ℂ) - T * I).re, (((2 : ℝ) : ℂ) + T * I).re]] ×ℂ
        [[(((-1 / 2 : ℝ) : ℂ) - T * I).im, (((2 : ℝ) : ℂ) + T * I).im]]) := by
    rw [ez1, ez2, ew1, ew2]
    exact (hD.mono hU).continuousOn
  have hd : ∀ x ∈ Set.Ioo (min (((-1 / 2 : ℝ) : ℂ) - T * I).re (((2 : ℝ) : ℂ) + T * I).re)
      (max (((-1 / 2 : ℝ) : ℂ) - T * I).re (((2 : ℝ) : ℂ) + T * I).re) ×ℂ
      Set.Ioo (min (((-1 / 2 : ℝ) : ℂ) - T * I).im (((2 : ℝ) : ℂ) + T * I).im)
      (max (((-1 / 2 : ℝ) : ℂ) - T * I).im (((2 : ℝ) : ℂ) + T * I).im) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (dslope H s₀) x := by
    intro s hs
    rw [ez1, ez2, ew1, ew2, Set.sdiff_empty, mem_reProdIm] at hs
    have h1 : -1 < s.re := by
      have := hs.1.1; rw [min_eq_left (by norm_num)] at this; linarith
    exact hD.differentiableAt (sg_isOpen_re_gt.mem_nhds h1)
  rw [rectBoundary_congr_edges (g := fun s => principalPart {s₀} 1 (fun _ _ => H s₀) s +
      dslope H s₀ s)]
  · rw [rectBoundary_residue _ _ {s₀} hP 1 le_rfl _ (dslope H s₀) ∅ Set.countable_empty hc hd]
    simp
  · intro u hu
    rw [ez1, ew1, Set.uIcc_of_le (by norm_num)] at hu
    rw [ez2, ew2]
    have hTa : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_nonneg hT0]
    have hTb : |T| = T := abs_of_nonneg hT0
    constructor
    · exact hpt _ (by rw [ps_re_add]; exact hu.1) (by rw [ps_re_add]; exact hu.2)
        (by rw [ps_im_add]; exact hTa.le) (Or.inr (Or.inr (by rw [ps_im_add]; exact hTa)))
    · exact hpt _ (by rw [ps_re_add]; exact hu.1) (by rw [ps_re_add]; exact hu.2)
        (by rw [ps_im_add]; exact hTb.le) (Or.inr (Or.inr (by rw [ps_im_add]; exact hTb)))
  · intro y hy
    rw [ez2, ew2, Set.uIcc_of_le (by linarith)] at hy
    rw [ez1, ew1]
    have hy' : |y| ≤ T := abs_le.mpr hy
    constructor
    · exact hpt _ (by rw [ps_re_add]; norm_num) (by rw [ps_re_add])
        (by rw [ps_im_add]; exact hy') (Or.inr (Or.inl (ps_re_add _ _)))
    · exact hpt _ (by rw [ps_re_add]) (by rw [ps_re_add]; norm_num)
        (by rw [ps_im_add]; exact hy') (Or.inl (ps_re_add _ _))

/-- **WS3 item 3: the shift.** For `T ⩾ 1`,
`(2π)⁻¹ ∫_{−T}^{T} G(2 + it) dt = (2π)⁻¹ ∫_{−T}^{T} G(−1/2 + it) dt + H(1 − β) + (horizontal sides)`,
where `H(1 − β) = L(1, χ)L(1, χ₁)L(1, χχ₁) X^{1−β} Φ₅(1 − β)` (`goldH_residue`). Only the pole at
`s = 1 − β` is crossed; `s = 0` is removable since `F(β) = 0`; the poles of `Φ₅` at
`−1, …, −5` lie to the left of `Re s = −1/2`. Unconditional. -/
theorem goldIntegrand_shift {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1)
    (hψ : liftMul χ χ₁ ≠ 1) {β X : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hz : LFunction χ₁ β = 0)
    (hX : 0 < X) {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in (-T)..T, goldIntegrand χ χ₁ β X (((2 : ℝ) : ℂ) + t * I)) / (2 * Real.pi) =
      (∫ t in (-T)..T, goldIntegrand χ χ₁ β X (((-1 / 2 : ℝ) : ℂ) + t * I)) / (2 * Real.pi) +
        goldH χ χ₁ β X (1 - β) +
        ((∫ x in (-1 / 2 : ℝ)..2, goldIntegrand χ χ₁ β X ((x : ℂ) + T * I)) -
          (∫ x in (-1 / 2 : ℝ)..2, goldIntegrand χ χ₁ β X ((x : ℂ) - T * I))) /
          (2 * Real.pi * I) :=
  rectBoundary_shift _ _ _ T _ (goldIntegrand_rectBoundary hχ hχ₁ hψ hβ hβ1 hz hX hT)

/-! ### WS3 item 4: the bounds on the edges, and Goldfeld's inequality -/

/-- `‖Φ₅(s)‖ ⩽ 120/m⁶` when `‖s + k‖ ⩾ m > 0` for `k = 0, …, 5`. -/
theorem phi5_norm_le_of {s : ℂ} {m : ℝ} (hm : 0 < m) (h : ∀ k : ℕ, k ≤ 5 → m ≤ ‖s + k‖) :
    ‖phi5 s‖ ≤ 120 / m ^ 6 := by
  have e : s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) =
      (s + (0 : ℕ)) * (s + (1 : ℕ)) * (s + (2 : ℕ)) * (s + (3 : ℕ)) * (s + (4 : ℕ)) *
        (s + (5 : ℕ)) := by push_cast; ring
  have hd : m ^ 6 ≤ ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5)‖ := by
    rw [e]; simp only [norm_mul]
    have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
    calc m ^ 6 = m * m * m * m * m * m := by ring
      _ ≤ _ := by gcongr
  rw [phi5, norm_div, show ‖(120 : ℂ)‖ = 120 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hd

/-- `‖a + it‖ ⩾ (|t| + 3)/7` when `|a| ⩾ 1/2`. -/
theorem sg_norm_ge_seventh {a t : ℝ} (ha : 1 / 2 ≤ |a|) : (|t| + 3) / 7 ≤ ‖(a : ℂ) + t * I‖ := by
  have h1 : |a| ≤ ‖(a : ℂ) + t * I‖ := by
    have := abs_re_le_norm ((a : ℂ) + t * I); simpa using this
  have h2 : |t| ≤ ‖(a : ℂ) + t * I‖ := by
    have := abs_im_le_norm ((a : ℂ) + t * I); simpa using this
  rcases le_or_gt (1 / 2) |t| with h | h
  · linarith
  · linarith

/-- **The left line.** There is an absolute `K` with
`‖G(−1/2 + it)‖ ⩽ K q² q₁² X^{−1/2} (1 + t²)⁻¹` (`3/4 ⩽ β < 1`, `X > 0`). -/
theorem goldIntegrand_left_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁), χ ≠ 1 → χ₁ ≠ 1 →
    liftMul χ χ₁ ≠ 1 → ∀ β X : ℝ, 3 / 4 ≤ β → β < 1 → 0 < X → ∀ t : ℝ,
      ‖goldIntegrand χ χ₁ β X (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) * (1 + t ^ 2)⁻¹ := by
  obtain ⟨KF, hKF, hF⟩ := goldFL_norm_le
  refine ⟨120 * 7 ^ 7 * KF, by positivity, fun q q₁ _ _ χ χ₁ hχ hχ₁ hψ β X hβ hβ1 hX t => ?_⟩
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I with hs
  set w : ℂ := (β : ℂ) + s with hw
  set A : ℝ := |t| + 3 with hA
  have hA0 : 0 < A := by positivity
  have hwre : w.re = β - 1 / 2 := by simp [hw, hs]; ring
  have hwim : w.im = t := by simp [hw, hs]
  have hw1 : w ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hwre] at this; simp at this; linarith
  have hFw := hF q q₁ χ χ₁ hχ hχ₁ hψ w hw1 (by rw [hwre]; linarith)
  have hwn : ‖w‖ + 2 ≤ A := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [hwre, hwim, abs_of_nonneg (by linarith : (0 : ℝ) ≤ β - 1 / 2)] at this
    rw [hA]; linarith
  have hwm : A / 7 ≤ ‖w - 1‖ := by
    have e : w - 1 = ((β - 3 / 2 : ℝ) : ℂ) + t * I := by
      rw [hw, hs]; push_cast; ring
    rw [e, hA]
    exact sg_norm_ge_seventh (by rw [abs_of_neg (by linarith)]; linarith)
  set Q : ℝ := (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hFb : ‖goldFL χ χ₁ w‖ ≤ 7 * KF * Q * A ^ 4 := by
    have h1 : ‖goldFL χ χ₁ w‖ * (A / 7) ≤ KF * Q * A ^ 5 := by
      calc ‖goldFL χ χ₁ w‖ * (A / 7) ≤ ‖goldFL χ χ₁ w‖ * ‖w - 1‖ :=
            mul_le_mul_of_nonneg_left hwm (norm_nonneg _)
        _ ≤ KF * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * (‖w‖ + 2) ^ 5 := hFw
        _ ≤ KF * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * A ^ 5 := by gcongr
        _ = KF * Q * A ^ 5 := by rw [hQ]; ring
    have h2 : 7 * KF * Q * A ^ 4 = KF * Q * A ^ 5 / (A / 7) := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]; exact h1
  have hXs : ‖(X : ℂ) ^ s‖ = X ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_eq_rpow_re_of_pos hX]; congr 1; simp [hs]; norm_num
  have hphi : ‖phi5 s‖ ≤ 120 / (A / 7) ^ 6 := by
    refine phi5_norm_le_of (by positivity) fun k _ => ?_
    have e : s + k = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) + t * I := by rw [hs]; push_cast; ring
    rw [e, hA]
    refine sg_norm_ge_seventh ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
  have hsq : 1 + t ^ 2 ≤ A ^ 2 := by
    rw [hA]; nlinarith [sq_abs t, abs_nonneg t]
  have hX0 : 0 ≤ X ^ (-(1 / 2 : ℝ)) := by positivity
  rw [goldIntegrand, ← hw, norm_mul, norm_mul, hXs]
  calc ‖goldFL χ χ₁ w‖ * X ^ (-(1 / 2 : ℝ)) * ‖phi5 s‖
      ≤ (7 * KF * Q * A ^ 4) * X ^ (-(1 / 2 : ℝ)) * (120 / (A / 7) ^ 6) := by gcongr
    _ = 120 * 7 ^ 7 * KF * Q * X ^ (-(1 / 2 : ℝ)) * (A ^ 2)⁻¹ := by field_simp
    _ ≤ 120 * 7 ^ 7 * KF * Q * X ^ (-(1 / 2 : ℝ)) * (1 + t ^ 2)⁻¹ := by
        gcongr
    _ = _ := by rw [hQ]; ring

/-- **The horizontal sides.** There is an absolute `K` with
`‖G(x ± iT)‖ ⩽ K q² q₁² X² T⁻²` for `−1/2 ⩽ x ⩽ 2`, `T ⩾ 1`, `X ⩾ 1`. -/
theorem goldIntegrand_horiz_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁), χ ≠ 1 → χ₁ ≠ 1 →
    liftMul χ χ₁ ≠ 1 → ∀ β X : ℝ, 3 / 4 ≤ β → β < 1 → 1 ≤ X → ∀ T : ℝ, 1 ≤ T →
    ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 2 → ∀ y : ℝ, |y| = T →
      ‖goldIntegrand χ χ₁ β X ((x : ℂ) + y * I)‖ ≤
        K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ 2 * (T ^ 2)⁻¹ := by
  obtain ⟨KF, hKF, hF⟩ := goldFL_norm_le
  refine ⟨120 * 6 ^ 5 * KF, by positivity,
    fun q q₁ _ _ χ χ₁ hχ hχ₁ hψ β X hβ hβ1 hX T hT x hx1 hx2 y hy => ?_⟩
  set s : ℂ := (x : ℂ) + y * I with hs
  set w : ℂ := (β : ℂ) + s with hw
  have hT0 : 0 < T := by linarith
  have hwre : w.re = β + x := by simp [hw, hs]
  have hwim : w.im = y := by simp [hw, hs]
  have hw1 : w ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [hwim] at this; simp at this
    rw [this, abs_zero] at hy; linarith
  have hFw := hF q q₁ χ χ₁ hχ hχ₁ hψ w hw1 (by rw [hwre]; linarith)
  have hwn : ‖w‖ + 2 ≤ 6 * T := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [hwre, hwim, hy, abs_of_nonneg (by linarith : (0 : ℝ) ≤ β + x)] at this
    linarith
  have hwm : T ≤ ‖w - 1‖ := by
    have := abs_im_le_norm (w - 1); rw [sub_im, hwim, Complex.one_im, sub_zero, hy] at this
    exact this
  set Q : ℝ := (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hFb : ‖goldFL χ χ₁ w‖ ≤ KF * Q * (6 * T) ^ 5 / T := by
    rw [le_div_iff₀ hT0]
    calc ‖goldFL χ χ₁ w‖ * T ≤ ‖goldFL χ χ₁ w‖ * ‖w - 1‖ :=
          mul_le_mul_of_nonneg_left hwm (norm_nonneg _)
      _ ≤ KF * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * (‖w‖ + 2) ^ 5 := hFw
      _ ≤ KF * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * (6 * T) ^ 5 := by gcongr
      _ = KF * Q * (6 * T) ^ 5 := by rw [hQ]; ring
  have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ 2 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have : s.re = x := by simp [hs]
    rw [this, show X ^ 2 = X ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hX hx2
  have hphi : ‖phi5 s‖ ≤ 120 / T ^ 6 := by
    refine phi5_norm_le_of hT0 fun k _ => ?_
    have := abs_im_le_norm (s + k)
    simp [hs] at this; rw [hy] at this; exact this
  rw [goldIntegrand, ← hw, norm_mul, norm_mul]
  calc ‖goldFL χ χ₁ w‖ * ‖(X : ℂ) ^ s‖ * ‖phi5 s‖
      ≤ (KF * Q * (6 * T) ^ 5 / T) * X ^ 2 * (120 / T ^ 6) := by gcongr
    _ = 120 * 6 ^ 5 * KF * Q * X ^ 2 * (T ^ 2)⁻¹ := by field_simp
    _ = _ := by rw [hQ]; ring

/-- `‖F(w)‖ ⩽ Σ ‖f(n) n^{−Re w}‖` for `Re w > 1`. -/
theorem goldFL_norm_le_tsum {q q₁ : ℕ} [NeZero q] [NeZero q₁] (χ : DirichletCharacter ℂ q)
    (χ₁ : DirichletCharacter ℂ q₁) {w : ℂ} (hw : 1 < w.re) :
    ‖goldFL χ χ₁ w‖ ≤ ∑' n, ‖LSeries.term (fun n => goldF χ χ₁ n) (w.re : ℂ) n‖ := by
  have hw' : 1 < ((w.re : ℝ) : ℂ).re := by simpa using hw
  have hsum := summable_norm_iff.mpr (LSeriesSummable_goldF χ χ₁ hw')
  have e : ∀ n, ‖LSeries.term (fun n => goldF χ χ₁ n) w n‖ =
      ‖LSeries.term (fun n => goldF χ χ₁ n) (w.re : ℂ) n‖ := by
    intro n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
  rw [goldFL, ← LSeries_goldF χ χ₁ hw, LSeries, ← tsum_congr e]
  exact norm_tsum_le_tsum_norm ((summable_congr e).mpr hsum)

/-- `G` is integrable on the line `Re s = 2`. -/
theorem goldIntegrand_right_integrable {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁} (hχ : χ ≠ 1) (hχ₁ : χ₁ ≠ 1)
    (hψ : liftMul χ χ₁ ≠ 1) {β X : ℝ} (hβ : 0 ≤ β) (hX : 0 < X) :
    MeasureTheory.Integrable fun t : ℝ => goldIntegrand χ χ₁ β X (((2 : ℝ) : ℂ) + t * I) := by
  set M := ∑' n, ‖LSeries.term (fun n => goldF χ χ₁ n) (((β + 2 : ℝ)) : ℂ) n‖
  have hl : Continuous fun t : ℝ => ((2 : ℝ) : ℂ) + t * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous fun t : ℝ => goldIntegrand χ χ₁ β X (((2 : ℝ) : ℂ) + t * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hw1 : (β : ℂ) + (((2 : ℝ) : ℂ) + t * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hF : DifferentiableAt ℂ (goldFL χ χ₁) ((β : ℂ) + (((2 : ℝ) : ℂ) + t * I)) := by
      unfold goldFL
      exact (((differentiableAt_riemannZeta hw1).mul ((differentiable_LFunction hχ) _)).mul
        ((differentiable_LFunction hχ₁) _)).mul ((differentiable_LFunction hψ) _)
    have hG : DifferentiableAt ℂ (goldIntegrand χ χ₁ β X) (((2 : ℝ) : ℂ) + t * I) := by
      have h1 : DifferentiableAt ℂ (fun s : ℂ => goldFL χ χ₁ ((β : ℂ) + s))
          (((2 : ℝ) : ℂ) + t * I) :=
        hF.comp _ ((differentiableAt_const _).add differentiableAt_id)
      have h2 : DifferentiableAt ℂ (fun s : ℂ => (X : ℂ) ^ s) (((2 : ℝ) : ℂ) + t * I) :=
        differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hX.ne'))
      have h3 := phi5_differentiableAt (s := ((2 : ℝ) : ℂ) + t * I) fun k _ =>
        sg_add_nat_ne_zero (by simp) k
      have e : goldIntegrand χ χ₁ β X =
          fun s => goldFL χ χ₁ ((β : ℂ) + s) * (X : ℂ) ^ s * phi5 s := rfl
      rw [e]; exact (h1.mul h2).mul h3
    exact ContinuousAt.comp (g := goldIntegrand χ χ₁ β X)
      (f := fun t : ℝ => ((2 : ℝ) : ℂ) + t * I) hG.continuousAt hl.continuousAt
  refine ((phi5_integrable (c := 2) (by norm_num)).norm.const_mul (M * X ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hre : 1 < ((β : ℂ) + (((2 : ℝ) : ℂ) + t * I)).re := by simp; linarith
  have hF := goldFL_norm_le_tsum χ χ₁ hre
  have hre' : ((β : ℂ) + (((2 : ℝ) : ℂ) + t * I)).re = β + 2 := by simp
  rw [hre'] at hF
  rw [goldIntegrand, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
  have hX2 : X ^ (((2 : ℝ) : ℂ) + t * I).re = X ^ 2 := by simp
  rw [hX2]
  have hphi : phi5 (((2 : ℝ) : ℂ) + t * I) = phi5 ((2 : ℝ) + t * I) := rfl
  calc ‖goldFL χ χ₁ ((β : ℂ) + (((2 : ℝ) : ℂ) + t * I))‖ * X ^ 2 * ‖phi5 (((2 : ℝ) : ℂ) + t * I)‖
      ≤ M * X ^ 2 * ‖phi5 (((2 : ℝ) : ℂ) + t * I)‖ := by gcongr
    _ = _ := by rw [hphi]

open Classical in
/-- **`S ⩾ (1 − 1/X)⁵`.** For real characters and `X ⩾ 1`, every term of the smoothed sum is a
non-negative real number and the term `n = 1` is `(1 − 1/X)⁵`. -/
theorem goldSum_ge {q q₁ : ℕ} {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁}
    (h : χ ^ 2 = 1) (h₁ : χ₁ ^ 2 = 1) (β : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    (1 - 1 / X) ^ 5 ≤ ‖goldSum χ χ₁ β X‖ := by
  have hX0 : 0 < X := by linarith
  set a : ℕ → ℂ := fun n => goldF χ χ₁ n * (n : ℂ) ^ (-(β : ℂ)) * rieszW (n / X) with ha
  have hfin : ∀ n ∉ Finset.range (⌊X⌋₊ + 1), a n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h1 : X < n := lt_of_lt_of_le (Nat.lt_floor_add_one X) (by exact_mod_cast hn)
    have h2 : 1 < (n : ℝ) / X := by rw [one_lt_div hX0]; exact h1
    rw [ha]; simp only; rw [rieszW_of_gt h2, mul_zero]
  have hnn : ∀ n, 0 ≤ a n := by
    intro n
    rw [ha]; simp only
    refine mul_nonneg (mul_nonneg (goldF_nonneg h h₁ n) ?_) ?_
    · rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, show (-(β : ℂ)) = ((-β : ℝ) : ℂ) by simp,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      exact Complex.zero_le_real.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · by_cases hle : (n : ℝ) / X ≤ 1
      · rw [rieszW_of_le hle, ← Complex.ofReal_pow]
        exact Complex.zero_le_real.mpr (pow_nonneg (by linarith) 5)
      · rw [rieszW_of_gt (not_le.mp hle)]
  have h1mem : 1 ∈ Finset.range (⌊X⌋₊ + 1) := by
    rw [Finset.mem_range]
    have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    omega
  have hS : goldSum χ χ₁ β X = ∑ n ∈ Finset.range (⌊X⌋₊ + 1), a n := tsum_eq_sum hfin
  have ha1 : (a 1).re = (1 - 1 / X) ^ 5 := by
    rw [ha]; simp only
    rw [goldF_one, Nat.cast_one, Complex.one_cpow, Nat.cast_one,
      rieszW_of_le (by rw [div_le_one hX0]; exact hX), ← Complex.ofReal_pow, one_mul, one_mul,
      Complex.ofReal_re]
  have hre : (1 - 1 / X) ^ 5 ≤ (goldSum χ χ₁ β X).re := by
    rw [hS, Complex.re_sum, ← ha1]
    exact Finset.single_le_sum (fun n _ => (Complex.nonneg_iff.mp (hnn n)).1) h1mem
  exact hre.trans (Complex.re_le_norm _)

/-- `∫_{−T}^{T} (1 + t²)⁻¹ dt ⩽ π`. -/
theorem sg_integral_inv_one_add_sq_le (T : ℝ) : ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
  rw [integral_inv_one_add_sq, Real.arctan_neg]
  have := Real.arctan_lt_pi_div_two T
  linarith

/-- The left integral: `‖∫_{−T}^{T} G(−1/2 + it) dt‖ ⩽ π K q² q₁² X^{−1/2}`. -/
theorem goldIntegrand_left_integral_le {K : ℝ} {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁} {β X : ℝ}
    (hb : ∀ t : ℝ, ‖goldIntegrand χ χ₁ β X (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) * (1 + t ^ 2)⁻¹)
    (hK : 0 ≤ K) (hX : 0 < X) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, goldIntegrand χ χ₁ β X (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) * Real.pi := by
  set C := K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ))
  have hC : 0 ≤ C := by positivity
  have hint : IntervalIntegrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) MeasureTheory.volume (-T) T := by
    refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
      fun t => (by positivity : (1 : ℝ) + t ^ 2 ≠ 0))
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall fun t _ => hb t) hint).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (sg_integral_inv_one_add_sq_le T) hC

/-- **WS3 item 4: Goldfeld's inequality.** There is an absolute `K > 0` such that for real
non-principal characters `χ` mod `q` and `χ₁` mod `q₁` whose product `χχ₁` (mod `q q₁`) is
non-principal, every zero `β ∈ [3/4, 1)` of `L(s, χ₁)` and every `X ⩾ 2`,
`(1 − 1/X)⁵ ⩽ X^{1−β} ‖L(1, χ)L(1, χ₁)L(1, χχ₁)‖ ‖Φ₅(1 − β)‖ + K q² q₁² X^{−1/2}`.
(The book's `(q q₁)^{O(1)}` is `q² q₁²`; `χχ₁ ≠ 1` holds when `χ ≠ χ₁` are primitive, as in
Brief 87's Page theorem.) Unconditional; nothing about the existence of zeros is assumed. -/
theorem goldfeld_inequality : ∃ K : ℝ, 0 < K ∧ ∀ (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁), χ ^ 2 = 1 → χ₁ ^ 2 = 1 →
    χ ≠ 1 → χ₁ ≠ 1 → liftMul χ χ₁ ≠ 1 → ∀ β : ℝ, 3 / 4 ≤ β → β < 1 →
    LFunction χ₁ β = 0 → ∀ X : ℝ, 2 ≤ X →
      (1 - 1 / X) ^ 5 ≤ X ^ (1 - β) *
          ‖LFunction χ 1 * LFunction χ₁ 1 * LFunction (liftMul χ χ₁) 1‖ *
          ‖phi5 (1 - (β : ℂ))‖ +
        K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨KL, hKL, hL⟩ := goldIntegrand_left_le
  obtain ⟨KH, hKH, hH⟩ := goldIntegrand_horiz_le
  refine ⟨KL / 2 + 1, by positivity,
    fun q q₁ _ _ χ χ₁ h h₁ hχ hχ₁ hψ β hβ hβ1 hz X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  set G := goldIntegrand χ χ₁ β X with hG
  set H₀ := goldH χ χ₁ β X (1 - β) with hH₀
  set S := goldSum χ χ₁ β X with hSdef
  set Q : ℝ := (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set B : ℝ := KL * Q * X ^ (-(1 / 2 : ℝ)) / 2 with hB
  set C : ℝ := 5 * KH * Q * X ^ 2 / (2 * Real.pi) with hCdef
  have hpi := Real.pi_pos
  -- the right line
  have hR := goldIntegrand_right_integrable hχ hχ₁ hψ (β := β) (by linarith) hX0
  have hSint := goldSum_eq_integral χ χ₁ (β := β) (c := 2) (by norm_num) (by linarith) hX0
  have hSval : S = (∫ t : ℝ, G (((2 : ℝ) : ℂ) + t * I)) / (2 * Real.pi) := by
    rw [hSdef, ← hSint, Complex.real_smul]; push_cast; ring
  have hlim : Filter.Tendsto (fun T : ℝ => (∫ t in (-T)..T, G (((2 : ℝ) : ℂ) + t * I)) /
      (2 * Real.pi)) Filter.atTop (nhds S) := by
    rw [hSval]
    exact (MeasureTheory.intervalIntegral_tendsto_integral hR Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id).div_const _
  -- the bound for each T ⩾ 1
  have hbd : ∀ T : ℝ, 1 ≤ T →
      ‖(∫ t in (-T)..T, G (((2 : ℝ) : ℂ) + t * I)) / (2 * Real.pi) - H₀‖ ≤ B + C * (T ^ 2)⁻¹ := by
    intro T hT
    rw [hG, goldIntegrand_shift hχ hχ₁ hψ hβ hβ1 hz hX0 hT]
    set Lf := ∫ t in (-T)..T, goldIntegrand χ χ₁ β X (((-1 / 2 : ℝ) : ℂ) + t * I)
    set h1 := ∫ x in (-1 / 2 : ℝ)..2, goldIntegrand χ χ₁ β X ((x : ℂ) + T * I)
    set h2 := ∫ x in (-1 / 2 : ℝ)..2, goldIntegrand χ χ₁ β X ((x : ℂ) - T * I)
    have e : Lf / (2 * Real.pi) + H₀ + (h1 - h2) / (2 * Real.pi * I) - H₀ =
        Lf / (2 * Real.pi) + (h1 - h2) / (2 * Real.pi * I) := by ring
    rw [e]
    have hLf : ‖Lf‖ ≤ KL * Q * X ^ (-(1 / 2 : ℝ)) * Real.pi := by
      have := goldIntegrand_left_integral_le (hL q q₁ χ χ₁ hχ hχ₁ hψ β X hβ hβ1 hX0) hKL hX0
        (T := T) (by linarith)
      rw [hQ]; convert this using 2; ring
    have hhb : ∀ y : ℝ, |y| = T → ∀ x ∈ Ι (-1 / 2 : ℝ) 2,
        ‖goldIntegrand χ χ₁ β X ((x : ℂ) + y * I)‖ ≤ KH * Q * X ^ 2 * (T ^ 2)⁻¹ := by
      intro y hy x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have := hH q q₁ χ χ₁ hχ hχ₁ hψ β X hβ hβ1 (by linarith) T hT x hx.1.le hx.2 y hy
      rw [hQ]; convert this using 2; ring
    have hh1 : ‖h1‖ ≤ KH * Q * X ^ 2 * (T ^ 2)⁻¹ * (5 / 2) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const
        (hhb T (abs_of_nonneg (by linarith)))
      rw [show |(2 : ℝ) - -1 / 2| = 5 / 2 by norm_num] at this; exact this
    have hh2 : ‖h2‖ ≤ KH * Q * X ^ 2 * (T ^ 2)⁻¹ * (5 / 2) := by
      have hb2 := hhb (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)])
      have : ∀ x ∈ Ι (-1 / 2 : ℝ) 2, ‖goldIntegrand χ χ₁ β X ((x : ℂ) - T * I)‖ ≤
          KH * Q * X ^ 2 * (T ^ 2)⁻¹ := by
        intro x hx
        have := hb2 x hx; rwa [show ((x : ℂ) + ((-T : ℝ) : ℂ) * I) = (x : ℂ) - T * I by
          push_cast; ring] at this
      have := intervalIntegral.norm_integral_le_of_norm_le_const this
      rw [show |(2 : ℝ) - -1 / 2| = 5 / 2 by norm_num] at this; exact this
    calc ‖Lf / (2 * Real.pi) + (h1 - h2) / (2 * Real.pi * I)‖
        ≤ ‖Lf‖ / (2 * Real.pi) + (‖h1‖ + ‖h2‖) / (2 * Real.pi) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_div, norm_div, ps_norm_two_pi, ps_norm_two_pi_I]
          gcongr
          exact norm_sub_le _ _
      _ ≤ (KL * Q * X ^ (-(1 / 2 : ℝ)) * Real.pi) / (2 * Real.pi) +
          (KH * Q * X ^ 2 * (T ^ 2)⁻¹ * (5 / 2) + KH * Q * X ^ 2 * (T ^ 2)⁻¹ * (5 / 2)) /
            (2 * Real.pi) := by gcongr
      _ = B + C * (T ^ 2)⁻¹ := by rw [hB, hCdef]; field_simp; ring
  -- the limit
  have hlimB : Filter.Tendsto (fun T : ℝ => B + C * (T ^ 2)⁻¹) Filter.atTop (nhds (B + C * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop two_ne_zero)))
  rw [mul_zero, add_zero] at hlimB
  have hSH : ‖S - H₀‖ ≤ B :=
    le_of_tendsto_of_tendsto ((hlim.sub_const H₀).norm) hlimB
      (Filter.eventually_atTop.mpr ⟨1, fun T hT => hbd T hT⟩)
  -- the residue's size
  have hH0 : ‖H₀‖ = X ^ (1 - β) *
      ‖LFunction χ 1 * LFunction χ₁ 1 * LFunction (liftMul χ χ₁) 1‖ * ‖phi5 (1 - (β : ℂ))‖ := by
    rw [hH₀, goldH_residue hz hβ1 X, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX0]
    simp only [sub_re, one_re, ofReal_re]
    ring
  have hlow := goldSum_ge h h₁ β (X := X) (by linarith)
  have hX' : 0 ≤ X ^ (-(1 / 2 : ℝ)) := by positivity
  calc (1 - 1 / X) ^ 5 ≤ ‖S‖ := hlow
    _ ≤ ‖H₀‖ + ‖S - H₀‖ := by
        have := norm_add_le H₀ (S - H₀); simp only [add_sub_cancel] at this; linarith
    _ ≤ ‖H₀‖ + B := by linarith
    _ ≤ _ := by
        rw [hH0, hB, hQ]
        have : KL * ((q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2) * X ^ (-(1 / 2 : ℝ)) / 2 ≤
            (KL / 2 + 1) * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) := by
          have hQ' : 0 ≤ (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) := by positivity
          nlinarith
        linarith

/-! ### WS4: Siegel's theorem (Theorems 12.9 and 12.10) -/

/-- For real `β > 0`, `β ≠ 1`, a lift `changeLevel` vanishes at `β` iff the character does: the
extra Euler factors `1 - χ(p)p^{-β}` are non-zero. -/
theorem LFunction_changeLevel_eq_zero_iff {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    LFunction (changeLevel hMN χ) β = 0 ↔ LFunction χ β = 0 := by
  have hs : (β : ℂ) ≠ 1 := by exact_mod_cast hβ1
  rw [LFunction_changeLevel hMN χ (Or.inr hs), mul_eq_zero]
  refine or_iff_left fun h => ?_
  obtain ⟨p, hp, h0⟩ := Finset.prod_eq_zero_iff.mp h
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hlt : ‖χ p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    simp only [neg_re, ofReal_re]
    have h1 : ‖χ p‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 : (p : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)
    calc ‖χ p‖ * (p : ℝ) ^ (-β) ≤ 1 * (p : ℝ) ^ (-β) := by gcongr
      _ < 1 := by rw [one_mul]; exact h2
  have : χ p * (p : ℂ) ^ (-(β : ℂ)) = 1 := by linear_combination -h0
  rw [this, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- If `χχ₁` (mod `q q₁`) is principal and `χ₁` is real, then `χ` and `χ₁` induce the same
character mod `q q₁`, so a zero `β ∈ (0, 1)` of `L(s, χ)` is a zero of `L(s, χ₁)`. -/
theorem LFunction_eq_zero_of_liftMul_eq_one {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ q₁} (h₁ : χ₁ ^ 2 = 1)
    (hψ : liftMul χ χ₁ = 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) (hz : LFunction χ β = 0) :
    LFunction χ₁ β = 0 := by
  have hreal : (changeLevel (dvd_mul_left q₁ q) χ₁) ^ 2 = 1 := by
    rw [← map_pow, h₁, map_one]
  have heq : changeLevel (dvd_mul_right q q₁) χ = changeLevel (dvd_mul_left q₁ q) χ₁ := by
    rw [eq_inv_of_mul_eq_one_left hψ, zf_real_inv_self hreal]
  have h2 : LFunction (changeLevel (dvd_mul_right q q₁) χ) β = 0 :=
    (LFunction_changeLevel_eq_zero_iff _ _ hβ hβ1).mpr hz
  rw [heq, LFunction_changeLevel_eq_zero_iff _ _ hβ hβ1] at h2
  exact h2

/-- `‖Φ₅(1 − β)‖ ⩽ 1/(1 − β)` for `β < 1`. -/
theorem phi5_one_sub_norm_le {β : ℝ} (hβ : β < 1) : ‖phi5 (1 - (β : ℂ))‖ ≤ 1 / (1 - β) := by
  have hr : 0 < 1 - β := by linarith
  have e : phi5 (1 - (β : ℂ)) = ((120 / ((1 - β) * (1 - β + 1) * (1 - β + 2) * (1 - β + 3) *
      (1 - β + 4) * (1 - β + 5)) : ℝ) : ℂ) := by
    rw [phi5]; push_cast; ring
  have hP : (120 : ℝ) ≤ (1 - β + 1) * (1 - β + 2) * (1 - β + 3) * (1 - β + 4) * (1 - β + 5) := by
    calc (120 : ℝ) = 1 * 2 * 3 * 4 * 5 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) hr]
  calc 120 * (1 - β) ≤ ((1 - β + 1) * (1 - β + 2) * (1 - β + 3) * (1 - β + 4) * (1 - β + 5)) *
        (1 - β) := mul_le_mul_of_nonneg_right hP hr.le
    _ = _ := by ring

/-- `log(q + 1) ⩽ 2 q^δ / δ` for `q ⩾ 1`, `0 < δ ⩽ 1`. -/
theorem sg_log_le_rpow {q : ℕ} (hq : 1 ≤ q) {dl : ℝ} (hdl : 0 < dl) (hdl1 : dl ≤ 1) :
    Real.log ((q : ℝ) + 1) ≤ 2 * (q : ℝ) ^ dl / dl := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := Real.log_le_rpow_div (x := (q : ℝ) + 1) (by positivity) hdl
  have h2 : ((q : ℝ) + 1) ^ dl ≤ 2 * (q : ℝ) ^ dl := by
    calc ((q : ℝ) + 1) ^ dl ≤ (2 * (q : ℝ)) ^ dl :=
          Real.rpow_le_rpow (by positivity) (by linarith) hdl.le
      _ = 2 ^ dl * (q : ℝ) ^ dl := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (q : ℝ) ^ dl := by
          gcongr
          calc (2 : ℝ) ^ dl ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdl1
            _ = 2 := Real.rpow_one 2
  calc Real.log ((q : ℝ) + 1) ≤ ((q : ℝ) + 1) ^ dl / dl := h1
    _ ≤ 2 * (q : ℝ) ^ dl / dl := by gcongr

/-- **The lower bound for `L(1, χ)` from Goldfeld's inequality.** There is an absolute `C > 0`:
if `χ₁` mod `q₁` has a zero `β₁ ∈ [1 − δ, 1)` (`0 < δ ⩽ 1/4`) and `χ` mod `q ⩾ q₁` is real
non-principal with `χχ₁` non-principal, then `C ⩽ q₁ ‖L(1, χ)‖ log(q + 1) q^{8δ}`.
(`X = (64K + 2)² q⁸` in `goldfeld_inequality`.) Unconditional. -/
theorem goldfeld_lower : ∃ C : ℝ, 0 < C ∧ ∀ (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (χ : DirichletCharacter ℂ q) (χ₁ : DirichletCharacter ℂ q₁), χ ^ 2 = 1 → χ₁ ^ 2 = 1 →
    χ ≠ 1 → χ₁ ≠ 1 → liftMul χ χ₁ ≠ 1 → q₁ ≤ q → ∀ dl : ℝ, 0 < dl → dl ≤ 1 / 4 →
    ∀ β₁ : ℝ, 1 - dl ≤ β₁ → β₁ < 1 → LFunction χ₁ β₁ = 0 →
      C ≤ (q₁ : ℝ) * ‖LFunction χ 1‖ * Real.log ((q : ℝ) + 1) * (q : ℝ) ^ (8 * dl) := by
  obtain ⟨K, hK, hG⟩ := goldfeld_inequality
  have hK0 := sgK0_pos
  set A : ℝ := (64 * K + 2) ^ 2 with hA
  have hA1 : 4 ≤ A := by rw [hA]; nlinarith
  have hA0 : 0 < A := by linarith
  refine ⟨1 / (64 * 80 * A * sgK0), div_pos one_pos (mul_pos (mul_pos (by norm_num) hA0) hK0),
    fun q q₁ _ _ χ χ₁ h h₁ hχ hχ₁ hψ hqq dl hdl hdl1 β₁ hβa hβb hz => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqq' : (q₁ : ℝ) ≤ q := by exact_mod_cast hqq
  have hq₁0 : (0 : ℝ) ≤ q₁ := Nat.cast_nonneg _
  have hq8 : 1 ≤ (q : ℝ) ^ 8 := one_le_pow₀ hq1
  set X : ℝ := A * (q : ℝ) ^ 8 with hX
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have hX0 : 0 < X := by linarith
  have hβ34 : 3 / 4 ≤ β₁ := by linarith
  have hr : 0 < 1 - β₁ := by linarith
  have hGi := hG q q₁ χ χ₁ h h₁ hχ hχ₁ hψ β₁ hβ34 hβb hz X hX2
  have h32 : 1 / 32 ≤ (1 - 1 / X) ^ 5 := by
    have h1 : 1 / X ≤ 1 / 2 := by rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
    have h2 : 1 / 2 ≤ 1 - 1 / X := by linarith
    calc (1 / 32 : ℝ) = (1 / 2) ^ 5 := by norm_num
      _ ≤ (1 - 1 / X) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
  have hq4 : 0 < (q : ℝ) ^ 4 := by positivity
  have hB : 0 < (64 * K + 2) * (q : ℝ) ^ 4 := mul_pos (by linarith) hq4
  have hsq : X ^ (-(1 / 2 : ℝ)) = ((64 * K + 2) * (q : ℝ) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hX0.le, ← Real.sqrt_eq_rpow, hX, hA,
      show (64 * K + 2) ^ 2 * (q : ℝ) ^ 8 = ((64 * K + 2) * (q : ℝ) ^ 4) ^ 2 by ring,
      Real.sqrt_sq hB.le]
  have herr : K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 * X ^ (-(1 / 2 : ℝ)) ≤ 1 / 64 := by
    rw [hsq, ← div_eq_mul_inv, div_le_div_iff₀ hB (by norm_num)]
    have h1 : (q₁ : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ hq₁0 hqq' 2
    have h2 : K * (q : ℝ) ^ 2 * (q₁ : ℝ) ^ 2 ≤ K * (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by gcongr
    nlinarith
  have hphi := phi5_one_sub_norm_le hβb
  have hL1 := LFunction_one_norm_le_of_zero_crude hχ₁ hβ34 hβb hz
  have hlog0 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlogψ : Real.log (((q * q₁ : ℕ) : ℝ) + 1) ≤ 2 * Real.log ((q : ℝ) + 1) := by
    have e : 2 * Real.log ((q : ℝ) + 1) = Real.log (((q : ℝ) + 1) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hqq' (by linarith : (0 : ℝ) ≤ q)]
  have hLψ : ‖LFunction (liftMul χ χ₁) 1‖ ≤ 2 * sgK0 * Real.log ((q : ℝ) + 1) := by
    calc _ ≤ sgK0 * Real.log (((q * q₁ : ℕ) : ℝ) + 1) := LFunction_one_norm_le_log hψ
      _ ≤ sgK0 * (2 * Real.log ((q : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlogψ hK0.le
      _ = _ := by ring
  have hqdl : 0 < (q : ℝ) ^ (8 * dl) := Real.rpow_pos_of_pos (by linarith) _
  have hXp : X ^ (1 - β₁) ≤ A * (q : ℝ) ^ (8 * dl) := by
    have h1 : X ^ (1 - β₁) ≤ X ^ dl := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : X ^ dl = A ^ dl * (q : ℝ) ^ (8 * dl) := by
      rw [hX, Real.mul_rpow hA0.le (by positivity),
        show (8 : ℝ) * dl = ((8 : ℕ) : ℝ) * dl by norm_num, Real.rpow_natCast_mul (by positivity)]
    have h3 : A ^ dl ≤ A := by
      calc A ^ dl ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = A := Real.rpow_one A
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hqdl.le)
  have hmain : 1 / 64 ≤ X ^ (1 - β₁) *
      ‖LFunction χ 1 * LFunction χ₁ 1 * LFunction (liftMul χ χ₁) 1‖ *
      ‖phi5 (1 - (β₁ : ℂ))‖ := by linarith
  rw [norm_mul, norm_mul] at hmain
  have hn1 : 0 ≤ 40 * (q₁ : ℝ) * (1 - β₁) := mul_nonneg (by positivity) hr.le
  have hn2 : 0 ≤ 2 * sgK0 * Real.log ((q : ℝ) + 1) := mul_nonneg (by linarith) hlog0
  have e1 : ‖LFunction χ 1‖ * ‖LFunction χ₁ 1‖ * ‖LFunction (liftMul χ χ₁) 1‖ ≤
      ‖LFunction χ 1‖ * (40 * q₁ * (1 - β₁)) * (2 * sgK0 * Real.log ((q : ℝ) + 1)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)) hLψ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hn1)
  have hn3 : 0 ≤ ‖LFunction χ 1‖ * (40 * q₁ * (1 - β₁)) * (2 * sgK0 * Real.log ((q : ℝ) + 1)) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hn1) hn2
  have e2 := mul_le_mul hXp e1 (by positivity) (mul_pos hA0 hqdl).le
  have e3 := mul_le_mul e2 hphi (norm_nonneg _) (mul_nonneg (mul_pos hA0 hqdl).le hn3)
  have heq : (A * (q : ℝ) ^ (8 * dl)) * (‖LFunction χ 1‖ * (40 * q₁ * (1 - β₁)) *
        (2 * sgK0 * Real.log ((q : ℝ) + 1))) * (1 / (1 - β₁)) =
      80 * A * sgK0 * ((q₁ : ℝ) * ‖LFunction χ 1‖ * Real.log ((q : ℝ) + 1) *
        (q : ℝ) ^ (8 * dl)) := by
    field_simp; ring
  rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hA0) hK0)]
  nlinarith [hmain, e3, heq]

/-- **From a lower bound for `L(1, χ)` to a zero-free interval.** If
`C ⩽ Q ‖L(1, χ)‖ log(q + 1) q^{8δ}` then every real zero `β < 1` of `L(s, χ)` has
`(1 − β) q^{11δ} ⩾ min(Cδ³/(32 Q K₀), δ/8)`, by WS2's `‖L(1, χ)‖ ⩽ (1 − β) 4K₀ log²(q + 1)`
for zeros within `1/(4 log(q + 1))` of `1`. -/
theorem zero_gap_of_lower {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {C Q dl : ℝ} (hQ : 0 < Q) (hdl : 0 < dl) (hdl1 : dl ≤ 1)
    (hlow : C ≤ Q * ‖LFunction χ 1‖ * Real.log ((q : ℝ) + 1) * (q : ℝ) ^ (8 * dl))
    {β : ℝ} (hβ1 : β < 1) (hz : LFunction χ β = 0) :
    min (C * dl ^ 3 / (32 * Q * sgK0)) (dl / 8) ≤ (1 - β) * (q : ℝ) ^ (11 * dl) := by
  have hK0 := sgK0_pos
  have hq2 := zf_level_ge_two hχ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hL1 := sg_log_ge_one hq2
  have hLle := sg_log_le_rpow (by omega : 1 ≤ q) hdl hdl1
  set Lg := Real.log ((q : ℝ) + 1) with hLg
  set P := (q : ℝ) ^ dl with hP
  set R := (q : ℝ) ^ (8 * dl) with hR
  have hP1 : 1 ≤ P := Real.one_le_rpow hq1 hdl.le
  have hR1 : 1 ≤ R := Real.one_le_rpow hq1 (by linarith)
  have h11 : (q : ℝ) ^ (11 * dl) = R * P ^ 3 := by
    rw [hR, hP, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  have hr : 0 ≤ 1 - β := by linarith
  have hLdl : Lg * dl ≤ 2 * P := by
    have := (le_div_iff₀ hdl).mp hLle; linarith
  by_cases hb : 1 - 1 / (4 * Lg) ≤ β
  · have hup := LFunction_one_norm_le_of_zero hχ hb hβ1 hz
    refine (min_le_left _ _).trans ?_
    have h2 : Lg ^ 3 * dl ^ 3 ≤ 8 * P ^ 3 := by
      have := pow_le_pow_left₀ (mul_nonneg (by linarith) hdl.le) hLdl 3
      calc Lg ^ 3 * dl ^ 3 = (Lg * dl) ^ 3 := by ring
        _ ≤ (2 * P) ^ 3 := this
        _ = 8 * P ^ 3 := by ring
    have hnn : 0 ≤ 4 * sgK0 * Q * (1 - β) * R :=
      mul_nonneg (mul_nonneg (by positivity) hr) (by linarith)
    have hchain : C * dl ^ 3 ≤ 32 * Q * sgK0 * ((1 - β) * (q : ℝ) ^ (11 * dl)) := by
      calc C * dl ^ 3 ≤ (Q * ((1 - β) * (4 * sgK0 * Lg ^ 2)) * Lg * R) * dl ^ 3 := by
            refine mul_le_mul_of_nonneg_right (hlow.trans ?_) (by positivity)
            have := mul_le_mul_of_nonneg_left hup hQ.le
            have h3 := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ Lg)
            exact mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = (4 * sgK0 * Q * (1 - β) * R) * (Lg ^ 3 * dl ^ 3) := by ring
        _ ≤ (4 * sgK0 * Q * (1 - β) * R) * (8 * P ^ 3) := mul_le_mul_of_nonneg_left h2 hnn
        _ = 32 * Q * sgK0 * ((1 - β) * (q : ℝ) ^ (11 * dl)) := by rw [h11]; ring
    rw [div_le_iff₀ (by positivity)]
    linarith
  · refine (min_le_right _ _).trans ?_
    have hb' : 1 / (4 * Lg) < 1 - β := by linarith [not_le.mp hb]
    have hPle : P ≤ (q : ℝ) ^ (11 * dl) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    calc dl / 8 ≤ P / (4 * Lg) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      _ = (1 / (4 * Lg)) * P := by ring
      _ ≤ (1 - β) * P := mul_le_mul_of_nonneg_right hb'.le (by linarith)
      _ ≤ (1 - β) * (q : ℝ) ^ (11 * dl) := mul_le_mul_of_nonneg_left hPle hr

/-- From `d ⩽ (1 − β) q^{11δ}` (`11δ ⩽ ε`, `0 ⩽ c ⩽ d`) to `β ⩽ 1 − c q^{−ε}`. -/
theorem sg_gap_to_bound {q ε dl c d β : ℝ} (hq1 : 1 ≤ q) (h11 : 11 * dl ≤ ε) (hc : 0 ≤ c)
    (hcd : c ≤ d) (h : d ≤ (1 - β) * q ^ (11 * dl)) : β ≤ 1 - c * q ^ (-ε) := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 < q ^ (11 * dl) := Real.rpow_pos_of_pos hq0 _
  have hr : 0 ≤ 1 - β := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.mp hn) hpos
    linarith
  have h2 : d ≤ (1 - β) * q ^ ε :=
    h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 h11) hr)
  have hqe : 0 < q ^ ε := Real.rpow_pos_of_pos hq0 _
  have h3 : c * q ^ (-ε) ≤ 1 - β := by
    rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_le_iff₀ hqe]
    linarith
  linarith

/-- `d ⩽ 1 − β` gives `d ⩽ (1 − β) q^{11δ}` (`q ⩾ 1`, `δ ⩾ 0`). -/
theorem sg_le_mul_rpow {q dl d β : ℝ} (hq1 : 1 ≤ q) (hdl : 0 ≤ dl) (h : d ≤ 1 - β) (hd : 0 ≤ d) :
    d ≤ (1 - β) * q ^ (11 * dl) :=
  h.trans (le_mul_of_one_le_right (hd.trans h) (Real.one_le_rpow hq1 (by linarith)))

/-- A real non-principal character mod `n + 1` with a real zero in `[1 − dl, 1)`. -/
def sgNearZero (dl : ℝ) (n : ℕ) : Prop :=
  ∃ χ : DirichletCharacter ℂ (n + 1), χ ^ 2 = 1 ∧ χ ≠ 1 ∧
    ∃ β : ℝ, 1 - dl ≤ β ∧ β < 1 ∧ LFunction χ β = 0

/-- Every real zero of a non-principal `L(s, χ)` is `< 1`. -/
theorem sg_zero_lt_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {β : ℝ}
    (hz : LFunction χ β = 0) : β < 1 := by
  by_contra hb
  exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using not_lt.mp hb) hz

/-- Siegel, the case where no real non-principal character at any level has a real zero in
`[1 − dl, 1)`: `c = dl`. -/
theorem siegel_case_none {ε dl : ℝ} (hdl0 : 0 < dl) (h11 : 11 * dl ≤ ε)
    (hP : ∀ n, ¬ sgNearZero dl n) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hsq : χ ^ 2 = 1) (hne : χ ≠ 1) (β : ℝ) (hz : LFunction χ β = 0) :
    β ≤ 1 - dl * (q : ℝ) ^ (-ε) := by
  have hβ1 := sg_zero_lt_one hne hz
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hβδ : β < 1 - dl := by
    by_contra hb
    exact hP n ⟨χ, hsq, hne, β, not_lt.mp hb, hβ1, hz⟩
  exact sg_gap_to_bound hq1 h11 hdl0.le le_rfl (sg_le_mul_rpow hq1 hdl0.le (by linarith) hdl0.le)

/-- The zeros of `L(s, χ₁)` stay a positive distance from `1` (ineffective: the distance is not
computed). -/
theorem sg_zero_gap_exists {q₁ : ℕ} [NeZero q₁] {χ₁ : DirichletCharacter ℂ q₁} (h₁ne : χ₁ ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, β < 1 → LFunction χ₁ β = 0 → η ≤ 1 - β := by
  have hcont : ContinuousAt (fun t : ℝ => LFunction χ₁ (t : ℂ)) 1 :=
    ContinuousAt.comp (g := LFunction χ₁) (f := fun t : ℝ => (t : ℂ))
      (differentiable_LFunction h₁ne _).continuousAt Complex.continuous_ofReal.continuousAt
  have hne1 : LFunction χ₁ ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_one]; exact LFunction_apply_one_ne_zero h₁ne
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hne1)
  refine ⟨η, hη, fun β hβ hz => ?_⟩
  by_contra hc
  refine hηs (y := β) ?_ hz
  rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith

/-- Siegel, the exceptional case: `χ₁` mod `n₁ + 1` has a real zero `β₁ ∈ [1 − dl, 1)` and no
smaller level has one. The constant depends on `n₁`, on `β₁` (through `goldfeld_lower`'s use of
it) and on `η` from `sg_zero_gap_exists`: it is ineffective. -/
theorem siegel_case_exceptional {ε dl : ℝ} (hdl0 : 0 < dl) (hdl1 : dl ≤ 1 / 44)
    (h11 : 11 * dl ≤ ε) {n₁ : ℕ} (χ₁ : DirichletCharacter ℂ (n₁ + 1)) (h₁sq : χ₁ ^ 2 = 1)
    (h₁ne : χ₁ ≠ 1) {β₁ : ℝ} (hβ₁a : 1 - dl ≤ β₁) (hβ₁b : β₁ < 1)
    (hβ₁z : LFunction χ₁ β₁ = 0) (hmin : ∀ n, n < n₁ → ¬ sgNearZero dl n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      χ ≠ 1 → ∀ β : ℝ, LFunction χ β = 0 → β ≤ 1 - c * (q : ℝ) ^ (-ε) := by
  obtain ⟨η, hη, hgapη⟩ := sg_zero_gap_exists h₁ne
  obtain ⟨C, hC, hCb⟩ := goldfeld_lower
  have hK0 := sgK0_pos
  have hq₁pos : (0 : ℝ) < ((n₁ + 1 : ℕ) : ℝ) := by positivity
  have hc₄0 : 0 < min (C * dl ^ 3 / (32 * ((n₁ + 1 : ℕ) : ℝ) * sgK0)) (dl / 8) :=
    lt_min (div_pos (mul_pos hC (pow_pos hdl0 3)) (mul_pos (mul_pos (by norm_num) hq₁pos) hK0))
      (by linarith)
  refine ⟨min dl (min η (min (C * dl ^ 3 / (32 * ((n₁ + 1 : ℕ) : ℝ) * sgK0)) (dl / 8))),
    lt_min hdl0 (lt_min hη hc₄0), fun q _ χ hsq hne β hz => ?_⟩
  have hc0 := (lt_min hdl0 (lt_min hη hc₄0)).le
  have hβ1 := sg_zero_lt_one hne hz
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  by_cases hβδ : β < 1 - dl
  · exact sg_gap_to_bound hq1 h11 hc0 (min_le_left _ _)
      (sg_le_mul_rpow hq1 hdl0.le (by linarith) hdl0.le)
  have hβδ' : 1 - dl ≤ β := not_lt.mp hβδ
  have hβ0 : 0 < β := by linarith
  by_cases hn : n < n₁
  · exact absurd ⟨χ, hsq, hne, β, hβδ', hβ1, hz⟩ (hmin n hn)
  have hn' : n₁ + 1 ≤ n + 1 := by omega
  by_cases hψ : liftMul χ χ₁ = 1
  · have hz₁ := LFunction_eq_zero_of_liftMul_eq_one h₁sq hψ hβ0 hβ1.ne hz
    exact sg_gap_to_bound hq1 h11 hc0 ((min_le_right _ _).trans (min_le_left _ _))
      (sg_le_mul_rpow hq1 hdl0.le (hgapη β hβ1 hz₁) hη.le)
  · have hlow := hCb (n + 1) (n₁ + 1) χ χ₁ hsq h₁sq hne h₁ne hψ hn' dl hdl0 (by linarith)
      β₁ hβ₁a hβ₁b hβ₁z
    have hgap := zero_gap_of_lower hne hq₁pos hdl0 (by linarith) hlow hβ1 hz
    exact sg_gap_to_bound hq1 h11 hc0 ((min_le_right _ _).trans (min_le_right _ _)) hgap

/-- **Siegel's theorem (Koukoulopoulos, Theorem 12.10, book p. 127), for real zeros.** For every
`ε > 0` there is `c(ε) > 0` such that `L(β, χ) ≠ 0` for every real `β > 1 − c(ε) q^{−ε}` and every
real non-principal Dirichlet character `χ` mod `q`.

**The constant is ineffective.** The proof (Goldfeld's, book pp. 126–127) splits on whether some
real non-principal character has a real zero in `[1 − δ, 1)`, `δ = min(ε, 1)/44`; if so it takes the
least such modulus `q₁` (`Nat.find`) and a zero `β₁` of such a `χ₁`, and the constant depends on
`q₁`, on `β₁` and on the distance from `1` to the zeros of `L(s, χ₁)`, none of which the argument
computes. No hypothesis is assumed: the theorem is unconditional, with an ineffective constant.

Primitivity is not needed: when `χχ₁` is principal the zeros of `L(s, χ)` in `(0, 1)` are zeros of
`L(s, χ₁)` (`LFunction_eq_zero_of_liftMul_eq_one`), which the constant already accounts for. -/
theorem siegel_theorem12_10 : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 → ∀ β : ℝ, LFunction χ β = 0 →
      β ≤ 1 - c * (q : ℝ) ^ (-ε) := by
  classical
  intro ε hε
  have hdl0 : 0 < min ε 1 / 44 := div_pos (lt_min hε one_pos) (by norm_num)
  have hdl1 : min ε 1 / 44 ≤ 1 / 44 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have h11 : 11 * (min ε 1 / 44) ≤ ε := by have := min_le_left ε 1; linarith
  by_cases hP : ∃ n, sgNearZero (min ε 1 / 44) n
  · -- the least level `n₁ + 1` with a real zero in `[1 − dl, 1)` (ineffective step)
    obtain ⟨χ₁, h₁sq, h₁ne, β₁, hβ₁a, hβ₁b, hβ₁z⟩ := Nat.find_spec hP
    exact siegel_case_exceptional hdl0 hdl1 h11 χ₁ h₁sq h₁ne hβ₁a hβ₁b hβ₁z
      fun n hn => Nat.find_min hP hn
  · exact ⟨_, hdl0, siegel_case_none hdl0 h11 (fun n h => hP ⟨n, h⟩)⟩

/-- **Siegel's theorem, primitive form (Koukoulopoulos, Theorem 12.9, book p. 126).** The case of
`siegel_theorem12_10` for primitive characters (primitivity is not used). Ineffective constant;
unconditional. -/
theorem siegel_theorem12_9 : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ β : ℝ,
      LFunction χ β = 0 → β ≤ 1 - c * (q : ℝ) ^ (-ε) :=
  fun ε hε => (siegel_theorem12_10 ε hε).imp fun _ ⟨hc, h⟩ =>
    ⟨hc, fun q _ χ _ hsq hne β hz => h q χ hsq hne β hz⟩

/-- **The headline (Stage A's target): Siegel's bound for the exceptional zero.** For every
`ε > 0` there is `c(ε) > 0` with `e.β ⩽ 1 − c(ε) q^{−ε}` for every modulus `q ⩾ 1` and every
recorded exceptional zero `e ∈ exData q` (Brief 88). The constant is ineffective (see
`siegel_theorem12_10`); the theorem is unconditional. -/
theorem siegel_exData : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q],
    ∀ e ∈ exData q, e.β ≤ 1 - c * (q : ℝ) ^ (-ε) :=
  fun ε hε => (siegel_theorem12_10 ε hε).imp fun _ ⟨hc, h⟩ =>
    ⟨hc, fun q _ e _ => h q e.χ e.sq_eq_one e.ne_one e.β e.isZero⟩

/-! ### WS5: the Siegel–Walfisz theorem for `ψ(x; q, a)` -/

/-- `x^β ⩽ x e^{−c√log x}` when `β − 1 ⩽ −c/Y` and `0 < Y ⩽ √log x` (`x > 1`, `c ⩾ 0`). -/
theorem sg_rpow_le_exp {x β c Y : ℝ} (hx : 1 < x) (hc : 0 ≤ c) (hY : 0 < Y)
    (hYs : Y ≤ Real.sqrt (Real.log x)) (hβ : β - 1 ≤ -c * Y⁻¹) :
    x ^ β ≤ x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  set s := Real.sqrt (Real.log x) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL
  have hss : s * s = Real.log x := Real.mul_self_sqrt hL.le
  have hinv : s⁻¹ ≤ Y⁻¹ := inv_anti₀ hY hYs
  have hsL : s = s⁻¹ * Real.log x := by
    rw [← hss, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  have hexp : (β - 1) * Real.log x ≤ -(c * s) := by
    have h1 : (β - 1) * Real.log x ≤ -c * Y⁻¹ * Real.log x :=
      mul_le_mul_of_nonneg_right hβ hL.le
    have h2 : c * s ≤ c * (Y⁻¹ * Real.log x) := by
      calc c * s = c * (s⁻¹ * Real.log x) := by rw [← hsL]
        _ ≤ c * (Y⁻¹ * Real.log x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hL.le) hc
    linarith
  calc x ^ β = Real.exp (Real.log x * β) := Real.rpow_def_of_pos hx0 β
    _ = Real.exp (Real.log x) * Real.exp ((β - 1) * Real.log x) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ x * Real.exp (-(c * s)) := by
        rw [Real.exp_log hx0]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hx0.le

/-- The exceptional term of Theorem 12.4 is `⩽ 2x e^{−c√log x}` at `q ⩽ (log x)^A`, with `c` the
constant of `siegel_exData` at `ε = 1/(2A)` (ineffective). -/
theorem exceptional_term_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hS : ∀ (q : ℕ) [NeZero q], ∀ e ∈ exData q, e.β ≤ 1 - c * (q : ℝ) ^ (-(1 / (2 * A))))
    (q : ℕ) [NeZero q] (a : ℕ) {x : ℝ} (hx : 1 < x) (hq : (q : ℝ) ≤ Real.log x ^ A) :
    ‖exChar q a * ((x ^ exBeta q / exBeta q : ℝ) : ℂ) / (q.totient : ℂ)‖ ≤
      2 * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have hphi : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rcases hex : exData q with _ | e
  · have h0 : exChar q a = 0 := by simp [exChar, hex]
    rw [h0, zero_mul, zero_div, norm_zero]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · have he : e ∈ exData q := Option.mem_def.mpr hex
    have hχa : exChar q a = e.χ a := by simp [exChar, hex]
    have hβ := exBeta_of_mem he
    have hhalf : 1 / 2 ≤ e.β := hβ ▸ exBeta_ge_half (χ := e.χ) ⟨e, he, rfl⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hqe : (q : ℝ) ^ (1 / (2 * A)) ≤ Real.sqrt (Real.log x) := by
      calc (q : ℝ) ^ (1 / (2 * A)) ≤ (Real.log x ^ A) ^ (1 / (2 * A)) :=
            Real.rpow_le_rpow hq0.le hq (by positivity)
        _ = Real.log x ^ (A * (1 / (2 * A))) := (Real.rpow_mul hL.le _ _).symm
        _ = Real.sqrt (Real.log x) := by
            rw [Real.sqrt_eq_rpow]; congr 1; field_simp
    have hb := hS q e he
    rw [Real.rpow_neg hq0.le] at hb
    have hβ' : e.β - 1 ≤ -c * ((q : ℝ) ^ (1 / (2 * A)))⁻¹ := by linarith
    have hxb := sg_rpow_le_exp hx hc.le (Real.rpow_pos_of_pos hq0 _) hqe hβ'
    have hxp : 0 < x ^ e.β := Real.rpow_pos_of_pos hx0 _
    have hpos : 0 < x ^ e.β / e.β := div_pos hxp (by linarith)
    rw [hχa, hβ, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg hpos.le]
    have hχ1 : ‖e.χ a‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2 : x ^ e.β / e.β ≤ 2 * x ^ e.β := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc ‖e.χ a‖ * (x ^ e.β / e.β) / q.totient ≤ ‖e.χ a‖ * (x ^ e.β / e.β) :=
          div_le_self (mul_nonneg (norm_nonneg _) hpos.le) hphi
      _ ≤ 1 * (x ^ e.β / e.β) := mul_le_mul_of_nonneg_right hχ1 hpos.le
      _ ≤ 2 * x ^ e.β := by rw [one_mul]; exact h2
      _ ≤ 2 * (x * Real.exp (-(c * Real.sqrt (Real.log x)))) := by linarith
      _ = _ := by ring

/-- **The Siegel–Walfisz theorem for `ψ`** (the `ψ` form of Koukoulopoulos' Theorem 12.1, book
p. 118, which is stated there for `π(x; q, a)`; the plan's A1). For
every `A > 0` there are `K, c > 0` such that for `(a, q) = 1`, `q ⩽ (log x)^A` and `x` above the
explicit threshold of `theorem12_4_logPower`,
`|ψ(x; q, a) − x/φ(q)| ⩽ K x e^{−c√log x}`.
Theorem 12.4 with Siegel's bound for the exceptional zero at `ε = 1/(2A)`. Unconditional; `K` and
`c` depend on `A`, and `c` is **ineffective** (through `siegel_exData`). This is the `ψ` form; the
`π(x; q, a)` form of `siegelWalfisz_obligation` is not derived here. -/
theorem siegelWalfisz_psi (A : ℝ) (hA : 0 < A) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ x : ℝ, 2 ≤ x → 5 ≤ Real.log x →
      ((Nat.factorial (⌈2 * A⌉₊ + 1) : ℕ) : ℝ) ^ 2 ≤ Real.log x →
      (q : ℝ) ≤ Real.log x ^ A →
      |psiAP x q a - x / q.totient| ≤ K * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
  obtain ⟨K, hK, h12⟩ := theorem12_4_logPower A
  obtain ⟨c, hc, hS⟩ := siegel_exData (1 / (2 * A)) (by positivity)
  have hc1 := zfC1_pos
  refine ⟨K + 2, min (zfC1 / 18) c, by linarith, lt_min (by positivity) hc,
    fun q _ a ha x hx2 hlx hfx hq => ?_⟩
  have hx1 : 1 < x := by linarith
  have hs0 : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hmain := h12 q a ha x hx2 hlx hfx hq
  have hEb := exceptional_term_le hA hc hS q a hx1 hq
  set s := Real.sqrt (Real.log x)
  set E := exChar q a * ((x ^ exBeta q / exBeta q : ℝ) : ℂ) / (q.totient : ℂ)
  set Ψ : ℂ := (psiAP x q a : ℂ) - x / (q.totient : ℂ) with hΨ
  have habs : |psiAP x q a - x / q.totient| = ‖Ψ‖ := by
    rw [hΨ, ← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have he1 : Real.exp (-(zfC1 / 18 * s)) ≤ Real.exp (-(min (zfC1 / 18) c * s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0))
  have he2 : Real.exp (-(c * s)) ≤ Real.exp (-(min (zfC1 / 18) c * s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0))
  have hx0 : 0 ≤ x := by linarith
  rw [habs]
  calc ‖Ψ‖ = ‖(Ψ + E) - E‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖Ψ + E‖ + ‖E‖ := norm_sub_le _ _
    _ ≤ K * x * Real.exp (-(zfC1 / 18 * s)) + 2 * x * Real.exp (-(c * s)) := add_le_add hmain hEb
    _ ≤ K * x * Real.exp (-(min (zfC1 / 18) c * s)) +
        2 * x * Real.exp (-(min (zfC1 / 18) c * s)) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 (mul_nonneg hK.le hx0))
          (mul_le_mul_of_nonneg_left he2 (by linarith))
    _ = (K + 2) * x * Real.exp (-(min (zfC1 / 18) c * s)) := by ring

end PsiQ2
